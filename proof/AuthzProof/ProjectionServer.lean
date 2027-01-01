module
public import AuthzProof.ProjectionAnswer
public import AuthzProof.ServerHistory

/-! §§3.8, 4.1. A context query through the service: from the caller, or from a
    pin already taken, in whatever state earlier calls and edits have left. -/

@[expose] public section
open Aeneas.Bounded authz
set_option linter.deprecated.syntax false

namespace AuthzProof.ProjectionServer
open Gives ProjectionAnswer ProjectionAnchors ProjectionContext ContextProjectionAnchors Hierarchy PlanNames NameOrder
open Grants Publication Enforcement ServerHistory FromDescriptors FreshnessComplete ContextReuse

/-! ## The scopes a caller's rules speak about -/

theorem stored_scopes {p : policy.document.Policy} {sites c who cred rules} (names : ScopeNames p)
    (h : Stored p sites c who cred (.Ok rules)) : ∀ r ∈ rules.val, Canonical r.scope := by
  have inv : ∀ {xs v}, Goes (StoredStep p sites c who cred) Accept v xs (.Ok rules) → xs ⊆ p.bindings.val →
      (∀ r ∈ v.val, Canonical r.scope) → ∀ r ∈ rules.val, Canonical r.scope := by
    intro xs
    induction xs with
    | nil => intro v h _ held; cases h with | nil eq => cases eq; exact held
    | cons a xs ih =>
      intro v h sub held
      cases h with
      | on step tail =>
        refine ih tail (fun _ m => sub (List.mem_cons_of_mem _ m)) ?_
        rcases step with ⟨_, step⟩ | ⟨_, eq⟩
        · obtain ⟨rule, made, _, _, _, eq, same⟩ := SchemaRules.Then.ok step
          cases same
          have made : Expansion.Expanded _ _ _ _ _ _ rule := made
          intro r m
          rw [eq] at m
          rcases List.mem_append.mp m with m | m
          · exact held r m
          · rw [List.mem_singleton.mp m]
            exact show Canonical rule.scope from made.1.1 ▸ names.assignments a (sub List.mem_cons_self)
        · cases eq; exact held
  exact inv h (fun _ m => m) (by simp)

theorem session_scopes {p : policy.document.Policy} {sites c who cred direct grants start final}
    (supplied : ∀ g ∈ grants, Supplied g) (held : ∀ r ∈ (start : Acc).2.val, Canonical r.scope)
    (h : Session p sites c who cred direct start grants (.Ok final)) : ∀ r ∈ final.2.val, Canonical r.scope := by
  induction grants generalizing start with
  | nil => cases h with | nil eq => cases eq; exact held
  | cons g grants ih =>
    cases h with
    | on step tail =>
      refine ih (fun g m => supplied g (List.mem_cons_of_mem _ m)) ?_ tail
      obtain ⟨_, _, h⟩ := checkpoint_ok step
      obtain ⟨rule, made, _, _, _, _, gate⟩ := expands_ok h
      have made : Expansion.Expanded _ _ _ _ _ _ rule := made
      intro r m
      rw [(established gate).2] at m
      rcases List.mem_append.mp m with m | m
      · exact held r m
      · rw [List.mem_singleton.mp m]
        exact show Canonical rule.scope from made.1.1 ▸ (supplied g List.mem_cons_self).1

/-- What compiling a caller's authority guarantees about it. -/
structure Usable (a : server.Authority) : Prop where
  fits : AuthorityFits a
  scopes : ∀ r ∈ a.rules.val, Canonical r.scope

theorem resolution_usable {s caller} {a : server.Authority} (ready : Serving s) (inv : Invocation s caller)
    (checked : Resolution s caller (.Ok a.rules, a.alerts)) : Usable a := by
  refine ⟨resolution_fits ready inv checked, ?_⟩
  obtain ⟨⟨notes, rules⟩ | _, read, same⟩ := checked
  case Err => cases same
  simp only [ToOutput, Prod.mk.injEq, core.result.Result.Ok.injEq] at same
  obtain ⟨_, prior, assigned, dynamic⟩ := read.ok
  rw [same.1]
  exact session_scopes inv.grants (stored_scopes (selected_names ready caller) assigned) dynamic

theorem pinned_usable {s caller revision pin} (ready : Serving s) (inv : Invocation s caller)
    (checked : Pinned s caller revision (.Ok pin)) : Usable pin.authority :=
  resolution_usable ready inv (pinned_fields checked).2.2.2.2.2.2

/-! ## One query -/

/-- A query the host can present: names came from the parser, text is text, and
    the machine can index one entry for each key, rule and anchor of the answer. -/
structure Presentable (s : server.Server) (rules : Nat) (q : context.Query) : Prop where
  anchors : ∀ n ∈ q.anchors.val, Canonical n
  floor : ∀ text, q.floor = some text → Utf8Valid text.bytes.val
  room : q.anchors.val.length * (s.store.catalog.keys.val.length * (rules + 1)) + 2 < UScalarTy.Usize.size

def Limits (s : server.Server) : Slice policy.document.Boundary :=
  match s.store.projection with
  | .Direct => alloc.vec.Vec.new _
  | _ => s.store.policy.boundaries

abbrev QueryReply := core.result.Result server.QueryOutput server.QueryError

/-- The projection of this authority over this store, with the caller's notices either way. The answer lends
    nothing: it has no basis, and it computed every context itself. -/
def Queried (s : server.Server) (a : server.Authority) (q : context.Query) (snapshot : context.Snapshot)
    (aliases : Slice alias.Alias) : QueryReply → Prop :=
  let reply := Answers s.store.catalog a.rules.val q snapshot s.descriptor_etag a.subject aliases s.store.projection (Limits s)
  fun
  | .Ok out => reply (.Ok out.response) ∧ out.alerts = a.alerts ∧ out.basis.bytes.val = [] ∧
      out.computed.val.map (·.val) = List.range out.response.contexts.val.length ∧ out.proof_expiry = snapshot.proof_expiry
  | .Err e => reply (.Err e.kind) ∧ e.alerts = a.alerts

/-- The same with stored proofs standing in for some of its contexts. -/
def Drawn (s : server.Server) (a : server.Authority) (q : context.Query) (snapshot : context.Snapshot)
    (aliases : Slice alias.Alias) (basis : Str) (proofs : List server.cache.SharedProof) (now : freshness.Timestamp) : QueryReply → Prop :=
  let reply := Reused s.store.catalog a.rules.val q snapshot s.descriptor_etag a.subject aliases s.store.projection (Limits s) basis proofs now
  fun
  | .Ok out => reply (.Ok (out.response, out.computed)) ∧ out.alerts = a.alerts ∧ out.basis = basis ∧ out.proof_expiry = snapshot.proof_expiry
  | .Err e => reply (.Err e.kind) ∧ e.alerts = a.alerts

/-- `r` is an answer to this query from this authority's rules over this store. -/
def Projects (s : server.Server) (a : server.Authority) (q : context.Query) (snapshot : context.Snapshot)
    (aliases : Slice alias.Alias) (r : context.Response) : Prop :=
  Answers s.store.catalog a.rules.val q snapshot s.descriptor_etag a.subject aliases s.store.projection (Limits s) (.Ok r)

private theorem alertsClone (xs : Slice policy.Alert) :
    alloc.vec.CloneVec.clone policy.Alert.Insts.CoreCloneClone xs = .ok xs := by
  refine alloc.vec.CloneVec.clone_eq_self_iff.mpr fun a _ => ?_
  simp [policy.Alert.Insts.CoreCloneClone.clone, textClone, nameClone, policy.AlertKind.Insts.CoreCloneClone.clone]

/-- §3.8. The proofs with this basis state what this authority's rules say now. -/
def Speaks (s : server.Server) (a : server.Authority) (q : context.Query) (basis : Str) (proofs : List server.cache.SharedProof) : Prop :=
  ∀ budget, Budget s.store.projection = some budget → basis.bytes.val ≠ [] → ∀ p ∈ proofs, p.basis = basis →
    Truthful s.store.catalog a.rules.val (Limits s) (Negotiated s.store.projection q.maximum) budget p

theorem drawn_exact (s : server.Server) (a : server.Authority) (q : context.Query) (snapshot : context.Snapshot)
    (aliases : Slice alias.Alias) (basis : Str) (proofs : Slice server.cache.SharedProof) (now : freshness.Timestamp)
    (ready : Serving s) (usable : Usable a) (asked : Presentable s a.rules.val.length q)
    (targets : Targets (.Verified aliases)) (truthful : Speaks s a q basis proofs.val) :
    ∃ out, server.Server.project s a q snapshot aliases basis proofs now = .ok out ∧ Drawn s a q snapshot aliases basis proofs.val now out := by
  obtain ⟨r, run, law⟩ := reused_exact s.store.catalog a.rules q snapshot s.descriptor_etag a.subject aliases
    s.store.projection (Limits s) basis proofs now (distinct_keys ready.store.catalog) asked.anchors targets asked.floor usable.scopes
    (by have := usable.fits.rules
        have : 512 * Storage.userEnd + 70000 < UScalarTy.Usize.size := by decide
        omega) asked.room truthful
  have limits : server.Server.boundaries s = .ok (Limits s) := by
    unfold server.Server.boundaries Limits
    cases s.store.projection <;> rfl
  unfold server.Server.project
  simp only [alertsClone, limits, alloc.vec.Vec.deref_eq, run, bind_ok]
  cases r with
  | Ok r => exact ⟨_, rfl, law, rfl, rfl, rfl⟩
  | Err e => exact ⟨_, rfl, law, rfl⟩

/-- Without a basis, whatever proofs are there. -/
theorem project_server (s : server.Server) (a : server.Authority) (q : context.Query) (snapshot : context.Snapshot)
    (aliases : Slice alias.Alias) (proofs : Slice server.cache.SharedProof) (now : freshness.Timestamp)
    (ready : Serving s) (usable : Usable a) (asked : Presentable s a.rules.val.length q) (targets : Targets (.Verified aliases)) :
    ∃ out, server.Server.project s a q snapshot aliases (Str.ofBytes []) proofs now = .ok out ∧ Queried s a q snapshot aliases out := by
  obtain ⟨out, run, law⟩ := drawn_exact s a q snapshot aliases (Str.ofBytes []) proofs now ready usable asked targets
    (fun _ _ h => absurd rfl h)
  refine ⟨out, run, ?_⟩
  cases out with
  | Err e => exact law
  | Ok out =>
    obtain ⟨law, alerts, basis, expiry⟩ := law
    obtain ⟨law, all⟩ := law.fresh fun _ _ st => stands_basis st rfl
    exact ⟨law, alerts, by rw [basis]; rfl, all, expiry⟩

theorem query_with_aliases_exact {i pin} (held : Held i pin) (usable : Usable pin.authority) (q : context.Query)
    (snapshot : context.Snapshot) (aliases : Slice alias.Alias) (targets : Targets (.Verified aliases))
    (asked : Presentable pin.server pin.authority.rules.val.length q) :
    ∃ out, server.point.Pin.query_with_aliases pin q snapshot aliases = .ok out ∧
      Queried pin.server pin.authority q snapshot aliases out :=
  project_server _ _ _ _ _ _ _ held.1.2 usable asked targets

def Plain : Slice alias.Alias := alloc.vec.Vec.new _

theorem plain_targets : Targets (.Verified Plain) := fun _ _ _ m => (List.not_mem_nil m).elim

theorem pin_query_exact {i pin} (held : Held i pin) (usable : Usable pin.authority) (q : context.Query)
    (snapshot : context.Snapshot) (asked : Presentable pin.server pin.authority.rules.val.length q) :
    ∃ out, server.point.Pin.query_permission_contexts pin q snapshot = .ok out ∧
      Queried pin.server pin.authority q snapshot Plain out :=
  query_with_aliases_exact held usable q snapshot Plain plain_targets asked

/-- The caller's authority is compiled first; if that faults the query is still
    judged, so a malformed one is never blamed on the server. -/
def Reported (s : server.Server) (caller : server.Caller) (q : context.Query) (snapshot : context.Snapshot)
    (out : QueryReply) : Prop :=
  ∃ reply, AuthorityFor s caller pb%"" reply ∧
    match reply with
    | .Ok a => Queried s a q snapshot Plain out
    | .Err status => (Asked s.store.catalog q Plain ∧ out = .Err ⟨.Fault, status.alerts⟩) ∨
        (¬ Asked s.store.catalog q Plain ∧ out = .Err ⟨.InvalidQuery, status.alerts⟩)

theorem query_permission_contexts_exact {i s} (current : Current i s) (caller : server.Caller) (q : context.Query)
    (snapshot : context.Snapshot) (inv : Invocation s caller)
    (asked : ∀ a, AuthorityFor s caller pb%"" (.Ok a) → Presentable s a.rules.val.length q)
    (names : ∀ n ∈ q.anchors.val, Canonical n) :
    ∃ out, server.Server.query_permission_contexts s caller q snapshot = .ok out ∧ Reported s caller q snapshot out := by
  obtain ⟨reply, _, run, rfl, only⟩ := compile current.2 inv pb%""
  have law := (only reply).mpr rfl
  unfold server.Server.query_permission_contexts
  simp only [run, bind_ok]
  cases reply with
  | Ok a =>
    have usable : Usable a := by
      obtain ⟨⟨_ | _, _⟩, resolved, same⟩ := law
      · obtain ⟨_, _, same⟩ := same; cases same; exact resolution_usable current.2 inv resolved
      · cases same
    obtain ⟨out, go, told⟩ := project_server s a q snapshot Plain (Array.to_slice (Std.Array.empty _)) snapshot.proof_expiry current.2 usable (asked a law) plain_targets
    exact ⟨out, go, _, law, told⟩
  | Err status =>
    obtain ⟨admitted, go, meaning⟩ := validate_query_exact s.store.catalog q Plain names plain_targets
    have go : context.validate_query s.store.catalog q (Array.to_slice (Std.Array.empty alias.Alias)) = .ok admitted := go
    simp only [lift, bind_ok, go]
    cases admitted with
    | Ok service =>
      obtain ⟨a, rfl, b, c, d⟩ := meaning
      exact ⟨_, rfl, _, law, .inl ⟨⟨a, b, c, d⟩, rfl⟩⟩
    | Err e =>
      obtain ⟨rfl, no⟩ := meaning
      exact ⟨_, rfl, _, law, .inr ⟨no, rfl⟩⟩

/-! ## Without aliases every anchor answers for itself -/

theorem plain_lands (catalog : descriptor.Catalog) (n : name.Name) (out) :
    Lands catalog Plain n out ↔ out = .Ok (some n) := by
  have still {w r} (h : Resolved (.Verified Plain) w r) : r.missing.val = [] ∧ r.visible = true ∧ r.indirect = false := by
    induction h with
    | initial => exact ⟨rfl, rfl, rfl⟩
    | next prior _ _ step ih =>
      obtain ⟨a, b, c⟩ := ih
      obtain ⟨picked, found, effect⟩ := step
      cases picked with
      | none => cases effect; exact ⟨a, b, c⟩
      | some x => simp only [Scan.Lookup] at found; exact absurd found.mem List.not_mem_nil
  constructor
  · rintro ⟨r, h, law⟩
    obtain ⟨a, b, c⟩ := still h
    simpa [AnchorOutcome, a, b, c] using law
  · rintro rfl
    have reach (w : List Str) (size : w.length < UScalarTy.Usize.size) :
        ∃ r, Resolved (.Verified Plain) w r ∧ r.segments.val = w ∧ r.known.val = w := by
      induction w using List.reverseRecOn with
      | nil => exact ⟨_, .initial, rfl, rfl⟩
      | append_singleton w x ih =>
        obtain ⟨r, h, e, k⟩ := ih (by simp at size; omega)
        exact ⟨{r with segments := ⟨w ++ [x], size⟩, known := ⟨w ++ [x], size⟩},
          .next (appended := ⟨w ++ [x], size⟩) (known := ⟨w ++ [x], size⟩) h (by rw [e]) (by rw [k])
            ⟨none, by simp [Scan.Lookup, Plain], rfl⟩, rfl, rfl⟩
    obtain ⟨r, h, _, _⟩ := reach n.segments.val n.segments.bound
    obtain ⟨a, b, c⟩ := still h
    exact ⟨r, h, by simp [AnchorOutcome, a, b, c]⟩

/-- After any admissible run of edits and calls, a context query is answered from
    exactly the state that run leaves. -/
theorem history_query {i bind s} (current : Current i s) (inputs : List Input) (data : Presented i bind s inputs) :
    ∃ results last, History.Trace (History.Executes invoke) s inputs results last ∧
      ∀ caller q snapshot, Invocation last caller → (∀ n ∈ q.anchors.val, Canonical n) →
        (∀ a, AuthorityFor last caller pb%"" (.Ok a) → Presentable last a.rules.val.length q) →
        ∃ out, server.Server.query_permission_contexts last caller q snapshot = .ok out ∧
          Reported last caller q snapshot out := by
  obtain ⟨results, last, run, held, _⟩ := history current inputs data
  exact ⟨results, last, run, fun caller q snapshot inv names asked =>
    query_permission_contexts_exact held caller q snapshot inv asked names⟩

#print axioms query_with_aliases_exact
#print axioms pin_query_exact
#print axioms query_permission_contexts_exact
#print axioms plain_lands
#print axioms history_query
end AuthzProof.ProjectionServer
