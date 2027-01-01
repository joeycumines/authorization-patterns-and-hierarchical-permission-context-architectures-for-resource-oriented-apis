module
public import AuthzProof.ProjectionServer
public import AuthzProof.ProofBasis

/-! §3.8, shared proofs from end to end. A host may keep what replies lend and
    hand it back to any later query, whichever caller, session, snapshot or
    publication that query has. The answer says what a projection made now would
    say, and lives no longer than the proofs it uses. -/

@[expose] public section
open Aeneas.Bounded authz
set_option linter.deprecated.syntax false

namespace AuthzProof.ProjectionCache
open Gives ProjectionServer ProjectionAnswer ProjectionAnchors ProjectionContext ProjectionGroups ContextProjectionAnchors
open Hierarchy PlanNames NameOrder Grants Publication Enforcement ContextReuse ProofBasis FreshnessComplete

/-! ## Who shares a cache -/

/-- §3.8, the host's duty. Where two servers that share a cache report one descriptor tag and one policy publication,
    they hold the same store. A server that is only ever replaced in place keeps this with itself. -/
def OneHistory (servers : server.Server → Prop) : Prop :=
  ∀ s t, servers s → servers t → s.descriptor_etag = t.descriptor_etag → s.store.revision = t.store.revision → s.store = t.store

/-- §3.8. No two sessions that share the cache have one SHA-256 digest, unless they add the same to the policy. Some
    pair of all possible sessions does, so this is about those that were there. -/
def Unmistaken (callers : server.Caller → Prop) : Prop :=
  ∀ a b, callers a → callers b → Seal (SessionSpelling.SessionText a) = Seal (SessionSpelling.SessionText b) →
    SessionSpelling.SessionText a = SessionSpelling.SessionText b

/-- The servers that share one cache, and the callers they answered. -/
structure Fleet where
  servers : server.Server → Prop
  callers : server.Caller → Prop

structure Fleet.Coherent (f : Fleet) : Prop where
  history : OneHistory f.servers
  sessions : Unmistaken f.callers

abbrev Resting (s : server.Server) (a : server.Authority) (q : context.Query) (snapshot : context.Snapshot) (claims : Str) : Option Inputs :=
  Basis s a (Negotiated s.store.projection q.maximum) snapshot claims

/-- One query through a pin of one of these servers. -/
structure Puts (f : Fleet) (s : server.Server) (caller : server.Caller) (revision : Str) (pin : server.Pin)
    (q : context.Query) (snapshot : context.Snapshot) (aliases : Slice alias.Alias) (claims : Str) : Prop where
  member : f.servers s
  known : f.callers caller
  serving : Serving s
  held : Invocation s caller
  pinned : Pinned s caller revision (.Ok pin)
  asked : Presentable s pin.authority.rules.val.length q
  targets : Targets (.Verified aliases)
  dated : ∀ r, Dated snapshot.source = some r → Sound r
  /-- The parts of the storage key are live together. -/
  live : ∀ i, Resting s pin.authority q snapshot claims = some i → Storage.Addressable 1 i.bytes

/-- A proof that these servers lent: some reply of theirs computed it, and that reply may itself have used lent
    proofs. Only `shared_proofs` makes one, so a cache holds nothing else. -/
inductive Lent (f : Fleet) : server.cache.SharedProof → Prop where
  | reply {s caller revision pin q snapshot aliases} {reuse : server.cache.Reuse} {o ps p}
      (puts : Puts f s caller revision pin q snapshot aliases reuse.claims_digest)
      (kept : ∀ p ∈ reuse.proofs.val, Lent f p)
      (answered : server.cache.Pin.query_with_proofs pin q snapshot aliases reuse = .ok (.Ok o))
      (small : o.response.key_sets.val.length < 2 ^ 31)
      (lends : server.cache.QueryOutput.shared_proofs o = .ok ps) (mem : p ∈ ps.val) : Lent f p

/-! ## Equal spellings, equal rules -/

theorem resting {s a q snapshot claims i} (h : Resting s a q snapshot claims = some i) :
    a.alerts.val = [] ∧ claims.bytes.val ≠ [] ∧ s.store.catalog.service = some i.service ∧ Dated snapshot.source = some i.revision ∧
      i = ⟨s.store.revision, i.service, s.descriptor_etag, i.revision, a.principal, a.session, claims,
        Negotiated s.store.projection q.maximum⟩ := by
  unfold Resting Basis at h
  split at h
  · cases h
  next open_ =>
    simp only [not_or, not_not] at open_
    obtain ⟨service, es, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨revision, er, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨open_.2, open_.1, es, er, rfl⟩

/-- Two queries whose bases hold one digest rest on one session. -/
theorem Fleet.Coherent.resting_apart {f : Fleet} (one : f.Coherent) {s t caller caller' revision revision' pin pin' q q' snapshot snapshot' aliases aliases'
    claims claims'} (a : Puts f s caller revision pin q snapshot aliases claims) (b : Puts f t caller' revision' pin' q' snapshot' aliases' claims')
    {i j : Inputs} (ha : Resting s pin.authority q snapshot claims = some i) (hb : Resting t pin'.authority q' snapshot' claims' = some j)
    (same : Seal i.session.bytes.val = Seal j.session.bytes.val) : i.session.bytes.val = j.session.bytes.val := by
  obtain ⟨_, _, _, _, ea⟩ := resting ha
  obtain ⟨_, _, _, _, eb⟩ := resting hb
  rw [ea, eb] at same ⊢
  dsimp only at same ⊢
  rw [pinned_session a.pinned, pinned_session b.pinned] at same ⊢
  exact one.sessions _ _ a.known b.known same

/-- **One basis, one set of rules.** Two queries that rest on the same inputs read the same store, and their callers
    resolve to the same rules, whatever either session is called or how long it lives. -/
theorem same_rules {f : Fleet} (one : f.Coherent) {s t caller caller' revision revision' pin pin' q q' snapshot snapshot' aliases aliases'
    claims claims'} (a : Puts f s caller revision pin q snapshot aliases claims) (b : Puts f t caller' revision' pin' q' snapshot' aliases' claims')
    {i : Inputs} (ha : Resting s pin.authority q snapshot claims = some i) (hb : Resting t pin'.authority q' snapshot' claims' = some i) :
    s.store = t.store ∧ pin.authority.rules = pin'.authority.rules ∧
      Negotiated s.store.projection q.maximum = Negotiated t.store.projection q'.maximum := by
  obtain ⟨_, _, _, _, ea⟩ := resting ha
  obtain ⟨_, _, _, _, eb⟩ := resting hb
  have same := ea.symm.trans eb
  simp only [Inputs.mk.injEq] at same
  obtain ⟨edition, _, etag, _, who, session, _, shape⟩ := same
  have store := one.history s t a.member b.member etag edition
  refine ⟨store, ?_, shape⟩
  obtain ⟨_, _, _, _, pa, _, ra⟩ := pinned_fields a.pinned
  obtain ⟨_, _, _, _, pb, _, rb⟩ := pinned_fields b.pinned
  have text : SessionSpelling.SessionText caller = SessionSpelling.SessionText caller' := by
    rw [← pinned_session a.pinned, ← pinned_session b.pinned, session]
  obtain ⟨cred, sites, grants⟩ := SessionSpelling.session_tells text (fun x m => (a.held.sites x m).1) (fun x m => (b.held.sites x m).1)
    (fun g m => (a.held.grants g m).1) (fun g m => (b.held.grants g m).1)
  have principal : caller.principal = caller'.principal := pa.symm.trans (who.trans pb)
  have agree : ∀ out, Resolution s caller out → Resolution t caller' out := fun out h => by
    unfold Resolution SelectedPolicy Storage.supplied at h ⊢
    rw [← principal, ← cred, ← sites, ← grants, ← store]
    exact h
  obtain ⟨_, _, _, rfl, only⟩ := resolution b.serving b.held
  have eq := ((only _).mp (agree _ ra)).trans ((only _).mp rb).symm
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at eq
  exact eq.1

/-! ## One query with proofs -/

theorem profile_exact (mode : context.Projection) (asked : context.Profile) : context.Projection.profile mode asked = .ok (Negotiated mode asked) := by
  cases mode with
  | Declarations | Direct => rfl
  | Indexed m b => cases m <;> cases asked <;> rfl

theorem query_with_proofs_drawn {f s caller revision pin q snapshot aliases} {reuse : server.cache.Reuse}
    (puts : Puts f s caller revision pin q snapshot aliases reuse.claims_digest)
    (speaks : ∀ basis : Str, basis.bytes.val = Spelled (Resting s pin.authority q snapshot reuse.claims_digest) →
      Speaks s pin.authority q basis reuse.proofs.val) :
    ∃ out basis, server.cache.Pin.query_with_proofs pin q snapshot aliases reuse = .ok out ∧
      basis.bytes.val = Spelled (Resting s pin.authority q snapshot reuse.claims_digest) ∧
      Drawn s pin.authority q snapshot aliases basis reuse.proofs.val reuse.now out := by
  obtain ⟨basis, rb, spelled⟩ := basis_exact s pin.authority (Negotiated s.store.projection q.maximum) snapshot reuse.claims_digest
    puts.live
  obtain ⟨out, run, law⟩ := drawn_exact s pin.authority q snapshot aliases basis reuse.proofs reuse.now puts.serving
    (pinned_usable puts.serving puts.held puts.pinned) puts.asked puts.targets (speaks basis spelled)
  refine ⟨out, basis, ?_, spelled, law⟩
  have same := (pinned_fields puts.pinned).2.1
  unfold server.cache.Pin.query_with_proofs
  rw [same, profile_exact, bind_ok, rb, bind_ok]
  exact run

/-- An answer is one context per pool, whatever proofs it used. -/
theorem answered {catalog rules q snapshot etag subject aliases mode boundaries r}
    (h : Answers catalog rules q snapshot etag subject aliases mode boundaries (.Ok r)) :
    ∃ budget pools, Budget mode = some budget ∧ Resolves catalog aliases q.anchors.val (.Ok pools) ∧
      Listed catalog rules boundaries (Negotiated mode q.maximum) budget pools.val r.contexts.val r.key_sets.val := by
  rcases h with ⟨_, bad⟩ | ⟨_, ⟨_, bad⟩ | ⟨_, ⟨_, _, bad⟩ | ⟨_, _, _, _, h⟩⟩⟩
  · cases bad
  · cases bad
  · cases bad
  revert h
  cases Budget mode with
  | none => intro h; cases h
  | some budget => rintro ⟨pools, resolved, _, _, _, listed⟩; exact ⟨budget, pools, rfl, resolved, listed⟩

private theorem matched {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys) {y : β} (m : y ∈ ys) :
    ∃ x ∈ xs, R x y := by
  induction h with
  | nil => exact absurd m List.not_mem_nil
  | cons r _ ih =>
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_, List.mem_cons_self, r⟩
    · obtain ⟨x, mx, h⟩ := ih m
      exact ⟨x, List.mem_cons_of_mem _ mx, h⟩

/-- What one reply lends, and that it is true. -/
theorem reply_lends {s a q snapshot aliases basis proofs now} {o : server.QueryOutput} {ps}
    (asked : Presentable s a.rules.val.length q) (drawn : Drawn s a q snapshot aliases basis proofs now (.Ok o))
    (small : o.response.key_sets.val.length < 2 ^ 31) (lends : server.cache.QueryOutput.shared_proofs o = .ok ps) :
    ∀ p ∈ ps.val, basis.bytes.val ≠ [] ∧ p.basis = basis ∧ ∃ budget, Budget s.store.projection = some budget ∧
      Truthful s.store.catalog a.rules.val (Limits s) (Negotiated s.store.projection q.maximum) budget p := by
  obtain ⟨⟨own, _, law, _, placed⟩, _, eb, _⟩ := drawn
  obtain ⟨budget, pools, mode, resolved, listed⟩ := answered law
  have listed : Listed s.store.catalog a.rules.val (Limits s) (Negotiated s.store.projection q.maximum) budget pools.val
      o.response.contexts.val o.response.key_sets.val := listed
  have whole : Whole o := by
    refine ⟨fun i m => ?_, listed.table, fun c m g mg => ?_, fun c m => ?_⟩
    · obtain ⟨_, here, _⟩ := (placed.2 i).mp m
      simpa using (List.getElem?_eq_some_iff.mp here).1
    · obtain ⟨_, _, d, _⟩ := matched listed.each m
      obtain ⟨x, mx, e, _⟩ := d.keys g mg
      exact ⟨x, mx, e⟩
    · have few := listed.few c m
      have one : 1 ≤ q.anchors.val.length := by
        obtain ⟨_, _, count, _⟩ := id resolved
        have := listed.each.length_eq
        have := List.length_pos_of_mem m
        omega
      have wide := asked.room
      have := Nat.mul_le_mul_right (s.store.catalog.keys.val.length * (a.rules.val.length + 1)) one
      omega
  intro p m
  obtain ⟨out, run, given⟩ := shared_proofs_exact o whole
  cases lends.symm.trans run
  split at given
  next none_ => rw [given] at m; exact absurd m List.not_mem_nil
  next some_ =>
    obtain ⟨c, mc, h⟩ := matched given m
    obtain ⟨_, _, _, each, _⟩ := id resolved
    exact ⟨eb ▸ some_, h.basis.trans eb, budget, mode, ProofBasis.Listed.lends listed (fun g m => (each g m).1) small mc h⟩

/-! ## Any cache of lent proofs -/

/-- **What is lent stays true** for every later query that rests on the same inputs. -/
theorem lent_speaks {f : Fleet} (one : f.Coherent) {p} (lent : Lent f p) :
    ∀ {t caller revision pin q snapshot aliases claims} (_ : Puts f t caller revision pin q snapshot aliases claims) {basis : Str},
      basis.bytes.val = Spelled (Resting t pin.authority q snapshot claims) → p.basis = basis → basis.bytes.val ≠ [] →
      ∀ budget, Budget t.store.projection = some budget →
        Truthful t.store.catalog pin.authority.rules.val (Limits t) (Negotiated t.store.projection q.maximum) budget p := by
  induction lent with
  | @reply s caller revision pin q snapshot aliases reuse o ps p puts _ answered small lends mem ih =>
    intro t caller' revision' pin' q' snapshot' aliases' claims' here basis' spelled' same some_ budget' mode'
    obtain ⟨out, basis, run, spelled, drawn⟩ := query_with_proofs_drawn puts fun basis spelled budget mode some_ p m same =>
      ih p m puts spelled same some_ budget mode
    cases answered.symm.trans run
    obtain ⟨_, eb, budget, mode, truth⟩ := reply_lends puts.asked drawn small lends p mem
    have eq : basis = basis' := eb.symm.trans same
    subst eq
    obtain ⟨i, hi, ei⟩ := spelled_some (spelled ▸ some_)
    obtain ⟨j, hj, ej⟩ := spelled_some (spelled' ▸ some_)
    have text : i.text = j.text := by rw [← ei, ← ej, ← spelled, ← spelled']
    obtain ⟨_, _, _, di, _⟩ := resting hi
    obtain ⟨_, _, _, dj, _⟩ := resting hj
    obtain ⟨rfl, _⟩ := Inputs.text_inj (x := []) (y := []) (by rw [text]) (puts.dated _ di) (here.dated _ dj) (Inputs.room (puts.live i hi))
      (one.resting_apart puts here hi hj)
    obtain ⟨store, rules, shape⟩ := same_rules one puts here hi hj
    have limits : Limits s = Limits t := by unfold Limits; rw [store]
    rw [store, mode'] at mode
    cases mode
    rw [← shape, ← rules, ← limits, ← store]
    exact truth

/-- **The answer to a query that hands back lent proofs.** A refusal is the one a fresh projection gives. An answer is
    one a fresh projection could give for the snapshot, except that it lives no longer than each proof it uses. -/
theorem shared_exact {f : Fleet} (one : f.Coherent) {s caller revision pin q snapshot aliases} {reuse : server.cache.Reuse}
    (puts : Puts f s caller revision pin q snapshot aliases reuse.claims_digest) (kept : ∀ p ∈ reuse.proofs.val, Lent f p) :
    ∃ out basis, server.cache.Pin.query_with_proofs pin q snapshot aliases reuse = .ok out ∧
      basis.bytes.val = Spelled (Resting s pin.authority q snapshot reuse.claims_digest) ∧
      Drawn s pin.authority q snapshot aliases basis reuse.proofs.val reuse.now out :=
  query_with_proofs_drawn puts fun _ spelled budget mode some_ p m same => lent_speaks one (kept p m) puts spelled same some_ budget mode

/-- Read as a projection: the reply's own deadline stands in for both of the snapshot's. -/
theorem Drawn.projects {s a q snapshot aliases basis proofs now} {o : server.QueryOutput}
    (h : Drawn s a q snapshot aliases basis proofs now (.Ok o)) :
    Projects s a q {snapshot with proof_expiry := o.response.stamp.expires, session_expiry := o.response.stamp.expires} aliases o.response := by
  obtain ⟨⟨own, _, law, _⟩, _⟩ := h
  rcases law with ⟨_, bad⟩ | ⟨asked, ⟨_, bad⟩ | ⟨valid, ⟨_, _, bad⟩ | ⟨token, expires, wire, _, law⟩⟩⟩
  · cases bad
  · cases bad
  · cases bad
  refine .inr ⟨asked, .inr ⟨valid, .inr ⟨token, o.response.stamp.expires, wire, ?_, ?_⟩⟩⟩
  · by_cases h : AuthzProof.Freshness.EarlierInstant o.response.stamp.expires o.response.stamp.expires
    · exact .inl ⟨h, rfl⟩
    · exact .inr ⟨h, rfl⟩
  · revert law
    cases Budget s.store.projection with
    | none => intro h; cases h
    | some budget =>
      rintro ⟨pools, resolved, stamp, rest⟩
      refine ⟨pools, resolved, ?_, rest⟩
      have stamp : ({o.response.stamp with expires := own} : context.Stamp) = _ := stamp
      simp only [context.Stamp.mk.injEq] at stamp
      obtain ⟨a, b, c, d, _⟩ := stamp
      cases e : o.response.stamp
      rw [e] at a b c d
      simp_all

/-! ## Where the host keeps them -/

/-- The anchors a reply to this query has contexts for, or none if it has no answer. -/
def Meets (s : server.Server) (q : context.Query) (aliases : Slice alias.Alias) (pools : List Pool) : Prop :=
  let answered (v : alloc.vec.Vec Pool) := Budget s.store.projection ≠ none ∧ Asked s.store.catalog q aliases ∧
    Alias.ValidForCatalog s.store.catalog aliases.val ∧ Resolves s.store.catalog aliases q.anchors.val (.Ok v)
  (∃ v, answered v ∧ pools = v.val) ∨ (∀ v, ¬ answered v) ∧ pools = []

theorem anchors_exact (s : server.Server) (q : context.Query) (aliases : Slice alias.Alias) (anchors : ∀ n ∈ q.anchors.val, Canonical n)
    (targets : Targets (.Verified aliases)) :
    ∃ out, context.anchors s.store.catalog q aliases s.store.projection = .ok out ∧
      Meets s q aliases (match out with | .Ok v => v.val | .Err _ => []) := by
  obtain ⟨admitted, rq, lq⟩ := validate_query_exact s.store.catalog q aliases anchors targets
  obtain ⟨good, rg, lg⟩ := Alias.valid_for_catalog_iff s.store.catalog aliases
  have tail (on : Budget s.store.projection ≠ none) : ∃ out, (do
      let r ← context.validate_query s.store.catalog q aliases
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let b1 ← alias.Aliases.valid_for_catalog (alias.Aliases.Verified aliases) s.store.catalog
        if b1 then context.resolve_anchors s.store.catalog (alloc.vec.Vec.deref q.anchors) aliases
        else Result.ok (core.result.Result.Err context.ContextError.Fault)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (alloc.vec.Vec Pool)
          (core.convert.FromSame context.ContextError) residual) = Result.ok out ∧
      Meets s q aliases (match out with | .Ok v => v.val | .Err _ => []) := by
    simp only [rq, bind_ok]
    cases admitted with
    | Err e =>
      obtain ⟨rfl, no⟩ := lq
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame]
      exact ⟨_, rfl, .inr ⟨fun v h => no h.2.1, rfl⟩⟩
    | Ok service =>
      obtain ⟨a, rfl, b, few, d⟩ := lq
      have asked : Asked s.store.catalog q aliases := ⟨a, b, few, d⟩
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, rg]
      cases good with
      | false => exact ⟨_, rfl, .inr ⟨fun v h => absurd (lg.mpr h.2.2.1) Bool.false_ne_true, rfl⟩⟩
      | true =>
        obtain ⟨pools, rp, lp⟩ := resolve_anchors_exact s.store.catalog q.anchors aliases anchors targets
          (by have : 1026 < UScalarTy.Usize.size := by decide
              omega)
        simp only [ite_true, alloc.vec.Vec.deref_eq, rp]
        refine ⟨_, rfl, ?_⟩
        cases pools with
        | Ok v => exact .inl ⟨v, ⟨on, asked, lg.mp rfl, lp⟩, rfl⟩
        | Err e =>
          obtain ⟨_, n, m, bad⟩ := lp
          exact .inr ⟨fun v h => h.2.2.2.1 n m bad, rfl⟩
  unfold context.anchors
  cases mode : s.store.projection with
  | Declarations => exact ⟨_, rfl, .inr ⟨fun v h => h.1 (by rw [mode]; rfl), rfl⟩⟩
  | Direct | Indexed _ _ => exact tail (by rw [mode]; simp [Budget])

/-- **One key for each context of the reply, in order.** There are none when nothing can be reused, or when the
    query has no answer. -/
theorem cache_keys_exact {f s caller revision pin q snapshot aliases claims}
    (puts : Puts f s caller revision pin q snapshot aliases claims)
    (live : ∀ i, Resting s pin.authority q snapshot claims = some i → ∀ pools, Meets s q aliases pools → ∀ g ∈ pools,
      Storage.Addressable 1 (i.bytes + g.1.path.bytes.val.length)) :
    ∃ keys pools, server.cache.Pin.cache_keys pin q snapshot aliases claims = .ok keys ∧ Meets s q aliases pools ∧
      keys.val.map (·.bytes.val) = match Resting s pin.authority q snapshot claims with
        | none => []
        | some i => pools.map fun g => KeyText i.text g.1 := by
  obtain ⟨found, ra, lands⟩ := anchors_exact s q aliases puts.asked.anchors puts.targets
  have same := (pinned_fields puts.pinned).2.1
  unfold server.cache.Pin.cache_keys
  rw [same, ra, bind_ok]
  cases found with
  | Err e => exact ⟨_, _, rfl, lands, by split <;> rfl⟩
  | Ok pools =>
    obtain ⟨basis, rb, spelled⟩ := basis_exact s pin.authority (Negotiated s.store.projection q.maximum) snapshot claims
      puts.live
    simp only [profile_exact, rb, textIsEmpty, bind_ok]
    cases h : Resting s pin.authority q snapshot claims with
    | none =>
      have blank : basis.bytes.val = [] := by rw [spelled]; unfold Resting at h; rw [h]; rfl
      simp only [blank, decide_true, ite_true]
      exact ⟨_, _, rfl, lands, rfl⟩
    | some i =>
      have text : basis.bytes.val = i.text := by rw [spelled]; unfold Resting at h; rw [h]; rfl
      have some_ : basis.bytes.val ≠ [] := text ▸ i.text_some
      simp only [some_, decide_false, Bool.false_eq_true, ite_false, alloc.vec.Vec.deref_eq]
      obtain ⟨keys, rk, written⟩ := entry_keys_exact basis pools fun g m => by
        have b := (live i h _ lands g m).count
        have a := i.text_length (i.fits (by omega))
        have c := SessionSpelling.part_length g.1.path
        have cap : 309 + Storage.userEnd < UScalarTy.Usize.size := by decide
        rw [text, KeyText, List.length_append]; omega
      exact ⟨keys, _, rk, lands, by rw [written, text]⟩

/-- A lent proof is filed under the basis of a reply that these servers gave. -/
theorem lent_basis {f : Fleet} (one : f.Coherent) {p} (lent : Lent f p) :
    Canonical p.anchor ∧ ∃ i : Inputs, p.basis.bytes.val = i.text ∧ Sound i.revision ∧ i.text.length < UScalarTy.Usize.size ∧
      ∃ caller, f.callers caller ∧ i.session.bytes.val = SessionSpelling.SessionText caller := by
  cases lent with
  | @reply s caller revision pin q snapshot aliases reuse o ps _ puts kept answered small lends mem =>
    obtain ⟨out, basis, run, spelled, drawn⟩ := shared_exact one puts kept
    cases answered.symm.trans run
    obtain ⟨some_, eb, _, _, truth⟩ := reply_lends puts.asked drawn small lends p mem
    obtain ⟨i, hi, ei⟩ := spelled_some (spelled ▸ some_)
    refine ⟨truth.name, i, by rw [eb, spelled, ei], puts.dated _ (resting hi).2.2.2.1, Inputs.room (puts.live i hi), caller, puts.known, ?_⟩
    rw [(resting hi).2.2.2.2]
    exact pinned_session puts.pinned

/-- **Two lent proofs share a storage key only when they have the same basis and anchor.** -/
theorem keys_apart {f : Fleet} (one : f.Coherent) {a b} (la : Lent f a) (lb : Lent f b)
    (same : KeyText a.basis.bytes.val a.anchor = KeyText b.basis.bytes.val b.anchor) : a.basis = b.basis ∧ a.anchor = b.anchor := by
  obtain ⟨ca, i, ei, si, ri, x, hx, ex⟩ := lent_basis one la
  obtain ⟨cb, j, ej, sj, _, y, hy, ey⟩ := lent_basis one lb
  rw [ei, ej] at same
  obtain ⟨rfl, anchor⟩ := key_tells same si sj ri (fun h => by rw [ex, ey] at h ⊢; exact one.sessions x y hx hy h) ca cb
  exact ⟨SessionSpelling.str (ei.trans ej.symm), anchor⟩

#print axioms same_rules
#print axioms lent_speaks
#print axioms shared_exact
#print axioms cache_keys_exact
#print axioms keys_apart
end AuthzProof.ProjectionCache
