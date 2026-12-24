module
public import AuthzProof.AdviceOffer
public import AuthzProof.ClientDecoded

/-! §§1.1, 4.4. **From the server's rules to the client's offer, over the wire.** The
    server answers a query from the caller's rules and encodes the answer; the client
    decodes whatever bytes arrive, in any order, over any finite history; and what it
    then offers for a call is what those rules decide. -/

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
set_option linter.deprecated.syntax false

namespace AuthzProof.AdviceDelivered
open Advice AdviceTruth AdviceOffer ClientTruth ClientDecoded Client ClientHistory History
open ProjectionServer Enforcement FromDescriptors Grants
open ServerHistory (Current)
open ClientLaws
open ContextWire (Encoding written_read)

/-- These bytes are the encoding of an answer computed from some caller's rules, whether asked directly, asked
    through a pin or stamped anew on a shared proof, and the world records those rules for the answer's stamp. -/
def Posted (world : World) (e : Encoding) (wire : Slice Std.U8) : Prop :=
  ∃ (i : Installation) (s : server.Server) (a : server.Authority) (q : context.Query) (snapshot : context.Snapshot)
      (aliases : Slice alias.Alias) (r : context.Response),
    Current i s ∧ (∀ x ∈ a.rules.val, Canonical x.scope) ∧ (∀ n ∈ q.anchors.val, Canonical n) ∧
    Genuine q snapshot s.descriptor_etag a.subject ∧ Projects s a q snapshot aliases r ∧
    e.write r = .ok wire ∧ wire.val.length ≤ 4194304 ∧ world r.stamp ⟨a.rules.val, Limits s⟩

/-- **What the server posts, the client reads back, and it was served from the recorded rules.** -/
theorem posted_served {world : World} {e : Encoding} {wire : Slice Std.U8} (h : Posted world e wire) :
    ∃ r b, e.read wire = .ok (.Ok r) ∧ world r.stamp b ∧ Served b r := by
  obtain ⟨i, s, a, q, snapshot, aliases, r, current, scopes, names, genuine, told, sent, fits, record⟩ := h
  obtain ⟨sendable, none⟩ := answer_sendable told (SchemaRules.catalog_spoken current.1) names scopes genuine
  have back := written_read e sendable sent fits
  rw [← none] at back
  exact ⟨r, _, back, record, scopes, _, q, snapshot, _, _, _, _, names, told⟩

/-! ## The descriptors a client holds -/

theorem step_catalog {c i out} (h : ClientHistory.Law c i out) :
    out.2.catalog = c.catalog ∨ ∃ cat etag, i = .refresh cat etag ∧ out.2.catalog = cat := by
  have refused (c : client.Client) (reason) : (Refusal c reason).2.catalog = c.catalog := by
    unfold Refusal; cases c.retention <;> rfl
  cases i with
  | invalidate => subst h; exact .inl rfl
  | dispatch anchors p =>
    obtain ⟨r, law, rfl⟩ := h
    rcases law.effects with ⟨_, rfl⟩ | ⟨_, g, _, _, rfl, _⟩ <;> exact .inl rfl
  | root =>
    obtain ⟨r, law, rfl⟩ := h
    rcases law.effects with ⟨_, rfl⟩ | ⟨_, g, _, _, rfl, _⟩ <;> exact .inl rfl
  | signIn s =>
    obtain ⟨r, law, rfl⟩ := h
    rcases law with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact .inl rfl
  | refresh cat etag =>
    obtain ⟨r, law, rfl⟩ := h
    rcases law with ⟨_, rfl⟩ | ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
    all_goals first | exact .inl rfl | exact .inr ⟨cat, etag, rfl, rfl⟩
  | malformed t =>
    obtain ⟨r, law, rfl⟩ := h
    rcases law with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact .inl ((refused _ _).trans (base_history c).2)
    · exact .inl rfl
  | receive t r now =>
    obtain ⟨d, law, rfl⟩ := h
    rcases law with ⟨_, en, env, law⟩ | ⟨_, rfl⟩
    case inr => exact .inl rfl
    cases en with
    | Err reason => cases law; exact .inl ((refused _ _).trans (base_history c).2)
    | Ok u =>
    rcases law with ⟨_, rfl⟩ | ⟨_, contexts, discarded, _, _, law⟩
    · exact .inl ((refused _ _).trans (base_history c).2)
    have added {b : client.Client} (installs : Installs b r contexts discarded d) : d.2.catalog = b.catalog := by
      obtain ⟨history, _, rfl⟩ := installs; rfl
    rcases law with ⟨_, rfl⟩ | ⟨_, ⟨_, law⟩ | ⟨_, law⟩⟩
    · exact .inl (base_history c).2
    · exact .inl ((added law).trans (base_history c).2)
    · exact .inl ((added law).trans (base_history c).2)

/-- The client only ever holds descriptors it began with or was given by a refresh. -/
theorem catalog_kept {P : descriptor.Catalog → Prop} {c inputs outputs last} (trace : Trace ClientHistory.Law c inputs outputs last)
    (first : P c.catalog) (later : ∀ cat etag, .refresh cat etag ∈ inputs → P cat) : P last.catalog := by
  induction trace with
  | nil => exact first
  | cons step _ ih =>
    refine ih ?_ fun cat etag m => later cat etag (List.mem_cons_of_mem _ m)
    rcases step_catalog step with same | ⟨cat, etag, rfl, same⟩
    · rw [same]; exact first
    · rw [same]; exact later cat etag List.mem_cons_self

theorem initial_state {cat session retention c} (h : Initializes cat session retention (.Ok c)) : c.catalog = cat ∧ c.history.val = [] := by
  rcases h with ⟨_, bad⟩ | ⟨_, ⟨_, bad⟩ | ⟨_, eq⟩⟩
  · cases bad
  · cases bad
  · cases eq; exact ⟨rfl, rfl⟩

/-! ## The whole chain -/

/-- What the host owes the client: genuine descriptors, and replies that are the server's own
    bytes or were damaged beyond decoding. -/
structure Faithful (world : World) (cat : descriptor.Catalog) (events : List Event) : Prop where
  catalog : Described cat
  refreshed : ∀ c etag own, .local (.refresh c etag) own ∈ events → Described c
  replies : ∀ t encoding wire now, .bytes t encoding wire now ∈ events →
    Posted world encoding wire ∨ ∃ e, encoding.read wire = .ok (.Err e)
  once : (events.flatMap Tickets).Nodup
  few : events.length ≤ 2 ^ 38

/-- What a client holds after its history: descriptors read from bytes, and contexts one caller's
    server answered with. -/
structure Informed (world : World) (c : client.Client) : Prop where
  known : Described c.catalog
  clean : InMemory c.history.val → Clean c.history.val
  honest : ∀ fr ∈ c.history.val, Honest world fr
  one : OneCaller c.history.val

/-- **§1.1, from bytes to state.** Start a client on any descriptors and run any finite list of
    events on replies the server encoded. Nothing panics, what it holds is what the server said, and its
    descriptors are ones it was given. -/
theorem delivered_from {world : World} (cat : descriptor.Catalog) (session : Str) (retention : client.Retention)
    (events : List Event) (faithful : Faithful world cat events) :
    ∃ inputs initial, List.Forall₂ Decodes events inputs ∧ client.Client.new cat session retention = .ok initial ∧
      Initializes cat session retention initial ∧
      ∀ start, initial = .Ok start → ∃ outputs last, Trace (Executes call) start inputs outputs last ∧ Trace Law start inputs outputs last ∧ Informed world last ∧
        ∀ P : descriptor.Catalog → Prop, P cat → (∀ c etag own, .local (.refresh c etag) own ∈ events → P c) → P last.catalog := by
  obtain ⟨inputs, initial, read, run, init, rest⟩ := wire_history cat session retention events faithful.once
  refine ⟨inputs, initial, read, run, init, ?_⟩
  rintro start rfl
  obtain ⟨outputs, last, trace, final, same⟩ := rest
  have law := (same outputs last).1.mp trace
  obtain ⟨cat0, empty⟩ := initial_state init
  have came := ProjectionServer.behind read
  have arrived : ∀ i ∈ inputs, Arrives i := fun i m => by
    obtain ⟨e, _, d⟩ := came i m
    obtain ⟨j, _, only, comes, _⟩ := decodes e
    exact only i d ▸ comes
  have sincere : Sincere world inputs := fun t r now m => by
    obtain ⟨e, me, d⟩ := came _ m
    cases e with
    | «local» input own => cases d; exact (own t r now rfl).elim
    | bytes t' e wire now' =>
      obtain ⟨answer, go, eq⟩ := d
      rcases faithful.replies t' e wire now' me with posted | ⟨e, bad⟩
      · obtain ⟨r', rules, back, at_, served⟩ := posted_served posted
        cases Result.ok.inj (go.symm.trans back)
        cases eq
        exact ⟨rules, at_, served⟩
      · cases Result.ok.inj (go.symm.trans bad); cases eq
  have kept (P : descriptor.Catalog → Prop) (first : P cat) (later : ∀ c etag own, .local (.refresh c etag) own ∈ events → P c) : P last.catalog := by
    refine catalog_kept (P := P) law (cat0 ▸ first) fun c etag m => ?_
    obtain ⟨e, me, d⟩ := came _ m
    cases e with
    | «local» input own => cases d; exact later c etag own me
    | bytes t e wire now =>
      obtain ⟨answer, _, eq⟩ := d
      cases answer <;> cases eq
  exact ⟨outputs, last, trace, law, ⟨kept _ faithful.catalog faithful.refreshed, fun held => history_clean law (Initializes.well init) empty arrived (by rw [← read.length_eq]; exact faithful.few) held,
    history_honest law empty sincere, one_caller final⟩, kept⟩

theorem delivered_state {world : World} (cat : descriptor.Catalog) (session : Str) (retention : client.Retention)
    (events : List Event) (faithful : Faithful world cat events) :
    ∃ inputs initial, List.Forall₂ Decodes events inputs ∧ client.Client.new cat session retention = .ok initial ∧
      ∀ start, initial = .Ok start → ∃ outputs last, Trace (Executes call) start inputs outputs last ∧ Informed world last := by
  obtain ⟨inputs, initial, read, run, _, rest⟩ := delivered_from cat session retention events faithful
  exact ⟨inputs, initial, read, run, fun start eq => by obtain ⟨outputs, last, trace, _, held, _⟩ := rest start eq; exact ⟨outputs, last, trace, held⟩⟩

/-- **§§1.1, 4.4, from bytes to offer.** Then ask that client for any call, in either encoding,
    under any ceiling. The offer is exactly §4.4's; and one unexpired snapshot's own rules allow
    every check it allowed, and refuse some check it refused. -/
theorem delivered_offer {world : World} (coherent : Coherent world) (cat : descriptor.Catalog) (session : Str) (retention : client.Retention)
    (events : List Event) (faithful : Faithful world cat events) :
    ∃ inputs initial, List.Forall₂ Decodes events inputs ∧ client.Client.new cat session retention = .ok initial ∧
      ∀ start, initial = .Ok start → ∃ outputs last, Trace (Executes call) start inputs outputs last ∧ Described last.catalog ∧
        (InMemory last.history.val → ∀ (now : freshness.Timestamp) (maximum : context.Profile) (request : request.Call) (ceiling : policy.Ceiling),
          ∃ out, client.Advice.offer ⟨last.catalog, last.history, now, maximum⟩ request ceiling = .ok out ∧
            Offered ⟨last.catalog, last.history, now, maximum⟩ request ceiling out ∧
            ∀ o, out = .Ok o → Kept world ⟨last.catalog, last.history, now, maximum⟩ request ceiling o) := by
  obtain ⟨inputs, initial, read, run, rest⟩ := delivered_state cat session retention events faithful
  refine ⟨inputs, initial, read, run, fun start begun => ?_⟩
  obtain ⟨outputs, last, trace, held⟩ := rest start begun
  refine ⟨outputs, last, trace, held.known, fun room now maximum request ceiling => ?_⟩
  obtain ⟨out, run, law⟩ := offer ⟨last.catalog, last.history, now, maximum⟩ held.known (held.clean room) request ceiling
  exact ⟨out, run, law, fun o e => offered_kept held.honest coherent held.one (e ▸ law)⟩

/-- **The same, whatever the client knows of the call's aliases.** Its hints name parsed names, and
    the ranges they leave open fit in memory. -/
theorem delivered_hints {world : World} (coherent : Coherent world) {last : client.Client} (held : Informed world last) (room : InMemory last.history.val)
    (now : freshness.Timestamp) (maximum : context.Profile) (asked : request.Call) (ceiling : policy.Ceiling)
    (hints : Slice alias.AliasHint) (targets : PlanNames.Targets (.Advisory hints))
    (fits : Alias.ValidHints last.catalog hints.val → ∀ m ∈ last.catalog.methods.val, ∀ p,
      request.bind_with_aliases last.catalog m asked (.Advisory hints) = .ok (.Ok p) → Breadth (AllChecks p) < UScalarTy.Usize.size) :
    ∃ out, client.Advice.offer_with_aliases ⟨last.catalog, last.history, now, maximum⟩ asked ceiling hints = .ok out ∧
      OfferedUnder (.Advisory hints) ⟨last.catalog, last.history, now, maximum⟩ asked ceiling out ∧
      ∀ o, out = .Ok o → KeptUnder (.Advisory hints) world ⟨last.catalog, last.history, now, maximum⟩ asked ceiling o := by
  obtain ⟨out, run, law⟩ := offer_with_aliases ⟨last.catalog, last.history, now, maximum⟩ held.known (held.clean room) asked ceiling hints targets fits
  exact ⟨out, run, law, fun o e => offered_kept held.honest coherent held.one (e ▸ law)⟩

#print axioms posted_served
#print axioms delivered_offer
#print axioms delivered_hints
end AuthzProof.AdviceDelivered
