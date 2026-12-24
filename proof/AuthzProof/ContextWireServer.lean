module
public import AuthzProof.ResponseEncodings
public import AuthzProof.ProjectionServer
public import AuthzProof.KeyText

/-! §3.6, §4.4. Every answer the server gives survives the wire: the client
    decodes exactly the response the projection built. -/

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
set_option linter.deprecated.syntax false

namespace AuthzProof.ProjectionServer
open Gives ProjectionAnswer ProjectionAnchors ProjectionContext ProjectionClaims ProjectionGroups ContextProjectionGeometry
open Grants Hierarchy PlanNames NameOrder Publication FromDescriptors Enforcement ServerHistory FreshnessComplete
open ContextWire hiding Claimed Path Then Named

/-- Permission keys are text with something in it. -/
def Speakable (catalog : descriptor.Catalog) : Prop :=
  ∀ k ∈ catalog.keys.val, k.permission.key.bytes.val ≠ [] ∧ Utf8Valid k.permission.key.bytes.val

theorem tag_sendable {catalog n t} (cn : Canonical n) (h : Tag catalog n t) : ScopeSendable t := by
  cases t with
  | Root => trivial
  | Resource m | Collection m =>
    obtain ⟨rfl, full, _⟩ := h
    exact cn.elim (fun r => (full r.1).elim) id

theorem rising_sorted {keys : List Str} (h : keys.Pairwise (Lt text)) : Rising keys := by
  intro i a b ha hb
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hb
  exact List.pairwise_iff_getElem.mp h i (i + 1) hi hj (Nat.lt_succ_self i)

theorem numbered_once {sets : List context.KeySet} (t : Table sets) (short : sets.length < 2 ^ 31) : (sets.map (·.id)).Nodup := by
  rw [List.nodup_iff_getElem?_ne_getElem?]
  intro i j lt hj same
  rw [List.length_map] at hj
  simp only [List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (Nat.lt_trans lt hj),
    Option.map_some, Option.some.injEq] at same
  have x := t.number short (List.getElem?_eq_getElem (Nat.lt_trans lt hj))
  have y := t.number short (List.getElem?_eq_getElem hj)
  rw [same] at x
  omega

/-- Every member on the right was matched with one on the left. -/
theorem behind {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys) :
    ∀ y ∈ ys, ∃ x ∈ xs, R x y := by
  induction h with
  | nil => intro c m; cases m
  | cons one _ ih =>
    intro c m
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_, List.mem_cons_self, one⟩
    · obtain ⟨g, mg, h⟩ := ih c m
      exact ⟨g, List.mem_cons_of_mem _ mg, h⟩

/-- Every key set in an answer can be sent and will pass the client's check. -/
theorem sets_sendable {catalog rules boundaries profile budget pools contexts sets} (speak : Speakable catalog)
    (h : Listed catalog rules boundaries profile budget pools contexts sets) (short : sets.length < 2 ^ 31) :
    (∀ s ∈ sets, KeySetSendable s) ∧ KeyTable sets := by
  have pos : ∀ s ∈ sets, 0 < s.id.val := fun s m => by
    obtain ⟨i, hi⟩ := List.getElem?_of_mem m
    have := h.table.number short hi
    omega
  refine ⟨fun s m => ⟨pos s m, fun k mk => ?_⟩, fun s m => ⟨pos s m, rising_sorted (h.table.sorted s m).1⟩, numbered_once h.table short⟩
  obtain ⟨c, mc, g, mg, same⟩ := h.used s m
  obtain ⟨_, _, described, _⟩ := behind h.each c mc
  obtain ⟨s', ms', id', keys⟩ := described.keys g mg
  obtain rfl := h.table.named short ms' m (id'.trans same)
  obtain ⟨entry, me, rfl, _⟩ := (keys k).mp mk
  exact speak entry me

/-- Each context in an answer can be sent. -/
theorem context_sendable {catalog rules boundaries anchor profile budget sets c} (table : Table sets) (short : sets.length < 2 ^ 31) (ca : Canonical anchor)
    (canon : ∀ r ∈ rules, Canonical r.scope) (d : Described catalog rules boundaries anchor profile budget sets c)
    (requested : ∀ n ∈ c.requested_anchors.val, Canonical n) : ContextSendable c := by
  refine ⟨d.here ▸ ca, fun g m => ?_, requested⟩
  obtain ⟨s, ms, id, keys⟩ := d.keys g m
  have full := (table.sorted s ms).2
  obtain ⟨k, mk⟩ := List.exists_mem_of_ne_nil _ full
  obtain ⟨entry, _, _, _, _, claim, claimed, tag, _, holes⟩ := (keys k).mp mk
  obtain ⟨cn, chs⟩ := claimed_neat ca canon claimed
  refine ⟨tag_sendable cn tag, ?_, fun t mt => ?_⟩
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem ms
    have := table.number short hi
    rw [← id]; omega
  · rw [show g.holes = claim.2.2 from holes] at mt
    have rest := claimed.2.2.2
    cases profile with
    | ScopedClaims =>
      obtain ⟨n, turn, tagged⟩ := (rest.2.2 t).mp mt
      exact tag_sendable (turn.1.canonical ca canon) tagged
    | GrantShaped => rw [rest.2.1] at mt; exact absurd mt List.not_mem_nil

/-- No two pools share an anchor, and no requested name sits in two pools. -/
theorem pools_apart {catalog aliases} {anchors : List name.Name} {pools : Vec Pool} (names : ∀ n ∈ anchors, Canonical n)
    (h : Resolves catalog aliases anchors (.Ok pools)) :
    pools.val.Pairwise fun g g' => g.1.path ≠ g'.1.path ∧ ∀ n ∈ g.2.val, ∀ m ∈ g'.2.val, n.path ≠ m.path := by
  obtain ⟨_, sorted, _, each, _⟩ := h
  refine List.Pairwise.imp_of_mem (fun {g g'} mg mg' lt => ?_) sorted
  have ne : g.1.path ≠ g'.1.path := fun same => before_irrefl _ (show Before (lead g) (lead g) from by
    have eq : lead g' = lead g := congrArg (fun s : Str => s.bytes.val) same.symm
    have lt : Before (lead g) (lead g') := lt
    rwa [eq] at lt)
  refine ⟨ne, fun n mn m mm same => ne ?_⟩
  obtain ⟨an, ln⟩ := ((each g mg).2.2.2 n).mp mn
  obtain ⟨am, lm⟩ := ((each g' mg').2.2.2 m).mp mm
  obtain rfl := name_inj (names n an) (names m am) (congrArg (fun s : Str => s.bytes.val) same)
  have := ln.unique lm
  rw [Option.some.inj (core.result.Result.Ok.inj this)]

theorem contexts_apart {catalog rules boundaries profile budget sets} {pools : List Pool} {contexts : List context.Context}
    (each : List.Forall₂ (fun g c => Described catalog rules boundaries g.1 profile budget sets c ∧
      c.requested_anchors = g.2) pools contexts)
    (apart : pools.Pairwise fun g g' => g.1.path ≠ g'.1.path ∧ ∀ n ∈ g.2.val, ∀ m ∈ g'.2.val, n.path ≠ m.path) :
    Apart contexts := by
  induction each with
  | nil => exact ⟨.nil, .nil⟩
  | cons one rest ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp apart
    obtain ⟨a, b⟩ := ih tail
    refine ⟨List.nodup_cons.mpr ⟨fun m => ?_, a⟩, List.pairwise_cons.mpr ⟨fun d md => ?_, b⟩⟩
    · obtain ⟨d, md, same⟩ := List.mem_map.mp m
      obtain ⟨g, mg, described, _⟩ := behind rest d md
      exact (head g mg).1 (by rw [← one.1.here, ← described.here]; exact same.symm)
    · obtain ⟨g, mg, _, asked⟩ := behind rest d md
      rw [one.2, asked]
      exact (head g mg).2

/-- What the host supplies with a query: text that is text, and real instants. -/
structure Genuine (q : context.Query) (snapshot : context.Snapshot) (etag subject : Str) : Prop where
  service : Utf8Valid q.service.bytes.val
  etag : Utf8Valid etag.bytes.val
  subject : Utf8Valid subject.bytes.val
  token : Utf8Valid snapshot.source.token.bytes.val
  proof : Time.Valid snapshot.proof_expiry
  session : Time.Valid snapshot.session_expiry

theorem served_token {snapshot : context.Snapshot} {q : context.Query} {token : Str} (h : WireToken snapshot q (.Ok token)) :
    token = snapshot.source.token := by
  have h : Fenced snapshot.source q.floor (.Ok token) := h
  unfold Fenced at h
  cases rep : snapshot.source.replica with
  | none => rw [rep] at h; exact core.result.Result.Ok.inj h
  | some replica =>
    rw [rep] at h
    obtain ⟨floor, _, h⟩ := h
    have reply : ∀ P, FenceReply snapshot.source P (.Ok token) → token = snapshot.source.token := by
      intro P h
      by_cases c : P
      · unfold FenceReply at h; rw [pick_true c] at h; exact core.result.Result.Ok.inj h
      · unfold FenceReply at h; rw [pick_false c] at h; cases h
    cases floor with
    | malformed => cases h
    | absent => exact reply _ h
    | reference => exact reply _ h

/-- **Any answer the projection gives can be sent**, unless it lists more key sets than the wire can number. -/
theorem answer_sendable {catalog : descriptor.Catalog} {rules : List policy.Rule} {q : context.Query}
    {snapshot : context.Snapshot} {etag subject : Str} {aliases : Slice alias.Alias} {mode : context.Projection}
    {boundaries : Slice policy.document.Boundary} {r : context.Response}
    (answer : Answers catalog rules q snapshot etag subject aliases mode boundaries (.Ok r)) (speak : Speakable catalog)
    (names : ∀ n ∈ q.anchors.val, Canonical n) (canon : ∀ r ∈ rules, Canonical r.scope)
    (genuine : Genuine q snapshot etag subject) (short : r.key_sets.val.length < 2 ^ 31) : ResponseSendable r ∧ r.discarded = ⟨0, by decide⟩ := by
  rcases answer with ⟨_, bad⟩ | ⟨_, ⟨_, bad⟩ | ⟨_, ⟨_, _, bad⟩ | ⟨token, expires, wire, least, reply⟩⟩⟩
  · cases bad
  · cases bad
  · cases bad
  cases b : Budget mode with
  | none => rw [b] at reply; cases reply
  | some budget =>
  rw [b] at reply
  obtain ⟨pools, resolved, stamp, _, dropped, listed⟩ := reply
  obtain ⟨sets, table⟩ := sets_sendable speak listed short
  have pooled := resolved.2.2.2.1
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, sets, table, fun c m => ?_, contexts_apart listed.each (pools_apart names resolved)⟩,
    UScalar.val_inj dropped⟩
  · rw [stamp]; exact genuine.service
  · rw [stamp]; exact genuine.etag
  · rw [stamp]; exact genuine.subject
  · rw [stamp, served_token wire]; exact genuine.token
  · rw [stamp]
    by_cases first : Freshness.EarlierInstant snapshot.proof_expiry snapshot.session_expiry
    · unfold Minimum at least; rw [pick_true first] at least; exact least ▸ genuine.proof
    · unfold Minimum at least; rw [pick_false first] at least; exact least ▸ genuine.session
  · obtain ⟨g, mg, described, asked⟩ := behind listed.each c m
    refine context_sendable listed.table short (pooled g mg).1 canon described fun n mn => ?_
    rw [asked] at mn
    exact names n (((pooled g mg).2.2.2 n).mp mn).1

/-- What the host supplies with a query, apart from what the server already holds. -/
structure Supplied (caller : server.Caller) (q : context.Query) (snapshot : context.Snapshot) : Prop where
  service : Utf8Valid q.service.bytes.val
  subject : Utf8Valid caller.subject_context.bytes.val
  token : Utf8Valid snapshot.source.token.bytes.val
  proof : Time.Valid snapshot.proof_expiry
  session : Time.Valid snapshot.session_expiry

theorem tag_text {c : descriptor.Catalog} {t : Str} (h : Etag.Tag c t) : Utf8Valid t.bytes.val := by
  rw [show t.bytes.val = _ from h, CatalogExtraLaws.etagSpec]
  exact Utf8Valid.of_ascii (CatalogExtraLaws.escapeBytes_ascii _)

/-- §4.4. **The client reads what the server answered.** Encode any answer to a
    context query in either encoding, and if it fits one message its decoder
    returns that same response: no context dropped, no error, no field changed. -/
theorem query_delivered {i s} (current : Current i s) (caller : server.Caller) (q : context.Query)
    (snapshot : context.Snapshot) (inv : Invocation s caller)
    (asked : ∀ a, AuthorityFor s caller pb%"" (.Ok a) → Presentable s a.rules.val.length q)
    (names : ∀ n ∈ q.anchors.val, Canonical n) (supplied : Supplied caller q snapshot)
    {out : server.QueryOutput} (served : server.Server.query_permission_contexts s caller q snapshot = .ok (.Ok out))
    (e : Encoding) {wire : Vec Std.U8} (sent : e.write out.response = .ok wire)
    (fits : wire.val.length ≤ 4194304) :
    e.read wire = .ok (.Ok out.response) := by
  obtain ⟨_, run, reply, law, told⟩ := query_permission_contexts_exact current caller q snapshot inv asked names
  cases Result.ok.inj (run.symm.trans served)
  cases reply with
  | Err status => rcases told with ⟨_, bad⟩ | ⟨_, bad⟩ <;> cases bad
  | Ok a =>
    obtain ⟨canon, subject⟩ : (∀ r ∈ a.rules.val, Canonical r.scope) ∧ a.subject = caller.subject_context := by
      obtain ⟨⟨_ | _, _⟩, resolved, same⟩ := law
      · cases same; exact ⟨(resolution_usable current.2 inv resolved).scopes, rfl⟩
      · cases same
    obtain ⟨sendable, none⟩ := answer_sendable told.1 (SchemaRules.catalog_spoken current.1) names canon
      ⟨supplied.service, tag_text current.2.tag, subject ▸ supplied.subject, supplied.token, supplied.proof, supplied.session⟩
      (Nat.lt_of_le_of_lt (Nat.le_trans (written_sets e sent) fits) (by decide))
    have back := written_read e sendable sent fits
    rw [← none] at back
    exact back

#print axioms answer_sendable
#print axioms query_delivered
end AuthzProof.ProjectionServer
