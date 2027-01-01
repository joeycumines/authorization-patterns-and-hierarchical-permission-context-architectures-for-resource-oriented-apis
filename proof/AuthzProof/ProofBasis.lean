module
public import AuthzProof.ProjectionAnswer
public import AuthzProof.SessionSpelling
public import AuthzProof.Digest

/-! §3.8, shared proofs. What a reply rests on is spelled with the length of
    every part, so two spellings agree only when all of the inputs do. Of what a
    session adds to the policy they hold the SHA-256 digest, so they agree as well
    when two sessions have one digest. A storage key adds the anchor. A reply lends one proof for each context it computed
    and gave in full, and the proof states what that context stated. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
set_option linter.deprecated.syntax false

namespace AuthzProof.ProofBasis
open Triple Freshness FreshnessComplete ProjectionAnswer ProjectionAnchors ProjectionContext ProjectionGroups
open ContextProjectionAnchors ContextReuse Hierarchy PlanNames NameOrder SessionSpelling

/-! ## What a reply rests on -/

/-- Every input a proof depends on, besides its anchor. -/
structure Inputs where
  publication : Std.U64
  service : Str
  etag : Str
  revision : freshness.Revision
  principal : Str
  session : Str
  claims : Str
  profile : context.Profile

def Opening : Bytes := (Str.ofBytes [112, 114, 111, 111, 102, 47, 50, 58]).bytes.val

def ProfileText : context.Profile → Bytes
  | .GrantShaped => Mark 103
  | .ScopedClaims => Mark 115

/-- The quoted SHA-256 digest of a text, as text. -/
def Seal (text : Bytes) : Bytes :=
  (Sha256.quoted (Sha256.nats text)).map fun n => ⟨n % UScalarTy.U8.size, Nat.mod_lt _ (by decide)⟩

theorem seal_length (text : Bytes) : (Seal text).length = 66 := by rw [Seal, List.length_map, Sha256.quoted_length]

theorem seal_exact (t : Str) (small : 8 * t.bytes.val.length < 18446744073709551616) :
    ∃ out : Str, server.digest.quoted t.bytes = .ok out ∧ out.bytes.val = Seal t.bytes.val := by
  obtain ⟨out, run, text⟩ := Sha256.exact t.bytes small
  refine ⟨out, run, ?_⟩
  rw [Seal, ← text, List.map_map]
  exact (List.map_id _).symm.trans (List.map_congr_left fun b _ => UScalar.val_inj (Nat.mod_eq_of_lt b.bound).symm)

def Inputs.text (i : Inputs) : Bytes :=
  Opening ++ (Count i.publication.val ++ (Part i.service.bytes.val ++ (Part i.etag.bytes.val ++
    (Part (TokenBytes i.revision) ++ (Part i.principal.bytes.val ++ (Part (Seal i.session.bytes.val) ++
      (Part i.claims.bytes.val ++ ProfileText i.profile)))))))

/-- A revision that `Revision.new` accepts, over text. -/
def Sound (r : freshness.Revision) : Prop := RevisionValid r ∧ Utf8Valid r.authority.bytes.val

/-- **Equal spellings, equal inputs**, whatever follows either of them, if equal digests mean equal sessions. -/
theorem Inputs.text_inj {a b : Inputs} {x y : Bytes} (h : a.text ++ x = b.text ++ y) (va : Sound a.revision) (vb : Sound b.revision)
    (room : a.text.length < UScalarTy.Usize.size)
    (apart : Seal a.session.bytes.val = Seal b.session.bytes.val → a.session.bytes.val = b.session.bytes.val) : a = b ∧ x = y := by
  have short : (TokenBytes a.revision).length < UScalarTy.Usize.size := by
    simp only [Inputs.text, Part, List.length_append] at room; omega
  simp only [Inputs.text, List.append_assoc] at h
  obtain ⟨publication, h⟩ := count_read _ _ _ _ (List.append_cancel_left h)
  obtain ⟨service, h⟩ := part_read _ _ _ _ h
  obtain ⟨etag, h⟩ := part_read _ _ _ _ h
  obtain ⟨revision, h⟩ := part_read _ _ _ _ h
  obtain ⟨principal, h⟩ := part_read _ _ _ _ h
  obtain ⟨session, h⟩ := part_read _ _ _ _ h
  obtain ⟨claims, h⟩ := part_read _ _ _ _ h
  obtain ⟨profile, rest⟩ : a.profile = b.profile ∧ x = y := by
    revert h
    cases a.profile <;> cases b.profile <;> intro h
    · exact ⟨rfl, (List.cons.inj h).2⟩
    · exact absurd (List.cons.inj h).1 (by decide)
    · exact absurd (List.cons.inj h).1 (by decide)
    · exact ⟨rfl, (List.cons.inj h).2⟩
  refine ⟨?_, rest⟩
  have revision := shared_reference_revision va.1 vb.1 va.2 short revision
  have service := str service
  have etag := str etag
  have principal := str principal
  have session := str (apart session)
  have claims := str claims
  have publication := UScalar.val_inj publication
  clear va vb room short h rest apart
  cases a; cases b
  dsimp only at *
  subst_vars; rfl

/-- What the parts of one basis take in memory. -/
def Inputs.bytes (i : Inputs) : Nat :=
  i.service.bytes.val.length + i.etag.bytes.val.length + i.revision.authority.bytes.val.length + i.principal.bytes.val.length +
    i.session.bytes.val.length + i.claims.bytes.val.length

private theorem token_length (r : freshness.Revision) : (TokenBytes r).length ≤ 45 + r.authority.bytes.val.length := by
  have a := decimalBytesSpec_length r.epoch
  have b := decimalBytesSpec_length r.counter
  have version : (Str.ofBytes [118, 49, 58]).bytes.val.length = 3 := rfl
  have colon : (Str.ofBytes [58]).bytes.val.length = 1 := rfl
  simp only [TokenBytes, List.length_append, version, colon]; omega

theorem Inputs.text_length (i : Inputs) (small : (TokenBytes i.revision).length < UScalarTy.Usize.size) :
    i.text.length ≤ 288 + i.bytes := by
  have token := token_length i.revision
  have count : (Count i.publication.val).length ≤ 21 := by
    have := decimalBytesSpec_length i.publication
    simp only [Count, List.length_append, List.length_singleton]; omega
  have mark : (ProfileText i.profile).length = 1 := by cases i.profile <;> rfl
  have start : Opening.length = 8 := rfl
  have wide : (Part (TokenBytes i.revision)).length ≤ 66 + i.revision.authority.bytes.val.length := by
    have := count_length small
    simp only [Part, List.length_append]; omega
  have a := part_length i.service
  have b := part_length i.etag
  have c := part_length i.principal
  have d : (Part (Seal i.session.bytes.val)).length ≤ 87 := by
    have := count_length (n := 66) (by decide)
    rw [Part, List.length_append, seal_length]; omega
  have e := part_length i.claims
  simp only [Inputs.text, Inputs.bytes, List.length_append]; omega

theorem Inputs.fits (i : Inputs) (small : i.bytes ≤ Storage.userEnd) : (TokenBytes i.revision).length < UScalarTy.Usize.size := by
  have cap : 288 + Storage.userEnd < UScalarTy.Usize.size := by decide
  have token := token_length i.revision
  unfold Inputs.bytes at small; omega

/-- The parts are live together, so the basis can be written. -/
theorem Inputs.room {i : Inputs} (live : Storage.Addressable 1 i.bytes) : i.text.length < UScalarTy.Usize.size := by
  have b := live.count
  have cap : 288 + Storage.userEnd < UScalarTy.Usize.size := by decide
  have a := i.text_length (i.fits (by omega))
  omega

/-- §3.8. Nothing rests on a snapshot without a revision, on authentication inputs that the host did not digest, or
    on policy that raised an alert. -/
def Basis (s : server.Server) (a : server.Authority) (profile : context.Profile) (snapshot : context.Snapshot) (claims : Str) :
    Option Inputs :=
  if claims.bytes.val = [] ∨ a.alerts.val ≠ [] then none
  else s.store.catalog.service.bind fun service => (Dated snapshot.source).map fun revision =>
    ⟨s.store.revision, service, s.descriptor_etag, revision, a.principal, a.session, claims, profile⟩

/-- The spelling, or nothing. -/
def Spelled (i : Option Inputs) : Bytes := (i.map Inputs.text).getD []

theorem spelled_some {i : Option Inputs} (h : Spelled i ≠ []) : ∃ x, i = some x ∧ Spelled i = x.text := by
  cases i with
  | none => exact absurd rfl h
  | some x => exact ⟨x, rfl, rfl⟩

theorem Inputs.text_some (i : Inputs) : i.text ≠ [] := by
  simp [Inputs.text, Opening, Str.ofBytes]

theorem basis_exact (s : server.Server) (a : server.Authority) (profile : context.Profile) (snapshot : context.Snapshot) (claims : Str)
    (live : ∀ i, Basis s a profile snapshot claims = some i → Storage.Addressable 1 i.bytes) :
    ∃ out, server.cache.basis s a profile snapshot claims = .ok out ∧ out.bytes.val = Spelled (Basis s a profile snapshot claims) := by
  have quiet : alloc.vec.Vec.is_empty a.alerts = .ok (decide (a.alerts.val = [])) := SchemaRules.empty_known _
  have given : core.str.Str.is_empty claims = .ok (decide (claims.bytes.val = [])) := textIsEmpty claims
  have source := source_revision snapshot.source
  have nothing (h : Basis s a profile snapshot claims = none) (out : Str) (e : out.bytes.val = []) :
      out.bytes.val = Spelled (Basis s a profile snapshot claims) := by rw [h, e]; rfl
  have named : descriptor.Catalog.api_service s.store.catalog = .ok s.store.catalog.service := by
    unfold descriptor.Catalog.api_service
    cases s.store.catalog.service <;> rfl
  unfold server.cache.basis
  simp only [alloc.string.String.new, named, bind_ok]
  cases es : s.store.catalog.service with
  | none => exact ⟨_, rfl, nothing (by unfold Basis; split <;> simp [es]) _ rfl⟩
  | some service =>
    simp only [source, bind_ok]
    cases er : Dated snapshot.source with
    | none => exact ⟨_, rfl, nothing (by unfold Basis; split <;> simp [es, er]) _ rfl⟩
    | some revision =>
      simp only [given, bind_ok]
      by_cases digest : claims.bytes.val = []
      · simp only [digest, decide_true, ite_true]
        exact ⟨_, rfl, nothing (by unfold Basis; simp [digest]) _ rfl⟩
      simp only [digest, decide_false, Bool.false_eq_true, ite_false, quiet, bind_ok]
      by_cases still : a.alerts.val = []
      case neg =>
        simp only [still, decide_false, Bool.false_eq_true, ite_false]
        exact ⟨_, rfl, nothing (by unfold Basis; simp [still]) _ rfl⟩
      simp only [still, decide_true, ite_true]
      have all : Basis s a profile snapshot claims =
          some ⟨s.store.revision, service, s.descriptor_etag, revision, a.principal, a.session, claims, profile⟩ := by
        unfold Basis; simp [digest, still, es, er]
      have here := live _ all
      have fits := Inputs.room here
      have small : 8 * a.session.bytes.val.length < 18446744073709551616 := by
        have b := here.count
        have cap : 8 * Storage.userEnd < 18446744073709551616 := by decide
        have part : a.session.bytes.val.length ≤ Inputs.bytes ⟨s.store.revision, service, s.descriptor_etag, revision, a.principal, a.session, claims, profile⟩ := by
          simp only [Inputs.bytes]; omega
        omega
      obtain ⟨sealed, rs, es⟩ := seal_exact a.session small
      have short : (TokenBytes revision).length < UScalarTy.Usize.size := by
        simp only [Inputs.text, Part, List.length_append] at fits; omega
      obtain ⟨token, _, rt, rfl, lt⟩ := revision_to_token revision short
      have lt : (token : Str).bytes.val = TokenBytes revision := (lt token).mpr rfl
      have view : freshness.SnapshotToken.as_str token = .ok (token : Str) := rfl
      have count : Writes (fun out => freshness.push_number out s.store.revision >>= fun o =>
          alloc.string.String.push_str o (Str.ofBytes [58])) (Count s.store.revision.val) := fun out room => by
        simp only [Count, List.length_append, List.length_singleton] at room
        obtain ⟨x, _, rx, rfl, lx⟩ := push_number out s.store.revision (by omega)
        have lx := (lx x).mpr rfl
        obtain ⟨y, ry, ly⟩ := Text.append x (Str.ofBytes [58]) (by rw [lx, List.length_append]; show _ + 1 < _; omega)
        refine ⟨y, by simp only [rx, ry, bind_ok], ?_⟩
        rw [ly, lx, Count, List.append_assoc]; rfl
      have last (p : context.Profile) : Writes (fun out => match p with
          | .GrantShaped => alloc.string.String.push_str out (Str.ofBytes [103])
          | .ScopedClaims => alloc.string.String.push_str out (Str.ofBytes [115])) (ProfileText p) := by
        cases p
        · exact (Writes.push (Str.ofBytes [103])).eq (fun _ => rfl) rfl
        · exact (Writes.push (Str.ofBytes [115])).eq (fun _ => rfl) rfl
      have whole := count.next ((text_writes service).next ((text_writes s.descriptor_etag).next ((text_writes token).next
        ((text_writes a.principal).next ((text_writes sealed).next ((text_writes claims).next (last profile)))))))
      obtain ⟨out, run, text⟩ := whole (Str.ofBytes [112, 114, 111, 111, 102, 47, 50, 58]) (by
        rw [lt, es]
        simpa only [Inputs.text, List.length_append, Opening] using fits)
      refine ⟨out, ?_, by rw [all, text, lt, es]; rfl⟩
      rw [← run]
      simp only [alloc.string.String.from_str, store.Store.impl.revision, alloc.string.String.deref, alloc.string.String.as_str, alloc.string.String.as_bytes, rt, rs, view,
        bind_ok, bind_assoc]
      rfl

/-! ## Storage keys -/

/-- The key of a proof for this anchor. -/
def KeyText (basis : Bytes) (anchor : name.Name) : Bytes := basis ++ Part anchor.path.bytes.val

/-- **Equal keys, equal inputs and anchors**, if equal digests mean equal sessions. -/
theorem key_tells {a b : Inputs} {n m : name.Name} (h : KeyText a.text n = KeyText b.text m) (va : Sound a.revision) (vb : Sound b.revision)
    (room : a.text.length < UScalarTy.Usize.size)
    (apart : Seal a.session.bytes.val = Seal b.session.bytes.val → a.session.bytes.val = b.session.bytes.val)
    (cn : Canonical n) (cm : Canonical m) : a = b ∧ n = m := by
  obtain ⟨same, h⟩ := Inputs.text_inj h va vb room apart
  exact ⟨same, name_inj cn cm (part_read _ _ [] [] (by simpa using h)).1⟩

theorem entry_key_exact (basis : Str) (anchor : name.Name) (room : (KeyText basis.bytes.val anchor).length < UScalarTy.Usize.size) :
    ∃ out, server.cache.entry_key basis anchor = .ok out ∧ out.bytes.val = KeyText basis.bytes.val anchor := by
  obtain ⟨out, run, text⟩ := text_writes anchor.path basis (by simpa only [KeyText, List.length_append] using room)
  exact ⟨out, by simp only [server.cache.entry_key, textClone, name.Name.as_str, alloc.string.String.deref, alloc.string.String.as_str, bind_ok]; exact run, text⟩

theorem entry_keys_exact (basis : Str) (anchors : Slice Pool)
    (room : ∀ g ∈ anchors.val, (KeyText basis.bytes.val g.1).length < UScalarTy.Usize.size) :
    ∃ out, server.cache.entry_keys basis anchors = .ok out ∧
      out.val.map (·.bytes.val) = anchors.val.map fun g => KeyText basis.bytes.val g.1 := by
  have walk : ⦃⌜True⌝⦄ server.cache.entry_keys_loop ⟨anchors.val⟩ basis (alloc.vec.Vec.new Str)
      ⦃⇓ out => ⌜out.val.map (·.bytes.val) = anchors.val.map fun g => KeyText basis.bytes.val g.1⌝⦄ := by
    refine loop_total (σ := core.slice.iter.Iter Pool × alloc.vec.Vec Str)
      (fun s => ∃ pre, anchors.val = pre ++ s.1.remaining ∧ s.2.val.map (·.bytes.val) = pre.map fun g => KeyText basis.bytes.val g.1)
      (fun s => s.1.remaining.length) _ ?_ _ ⟨[], rfl, rfl⟩ (by simp [LoopBound.steps])
    rintro ⟨⟨rest⟩, keys⟩ ⟨pre, split, written⟩
    dsimp only at split written
    refine total_iff.mpr fun _ => ?_
    unfold server.cache.entry_keys_loop.body
    cases rest with
    | nil =>
      simp only [core.slice.iter.IteratorSliceIter.next_nil, bind_ok]
      rw [List.append_nil] at split
      exact ⟨_, rfl, by rw [split]; exact written⟩
    | cons g rest =>
      have mg : g ∈ anchors.val := by rw [split]; simp
      obtain ⟨key, rk, ek⟩ := entry_key_exact basis g.1 (room g mg)
      have count := congrArg List.length written
      have len := congrArg List.length split
      simp only [List.length_append, List.length_cons, List.length_map] at len count
      have bound := anchors.bound
      obtain ⟨keys', rp, ep⟩ := total (push_spec keys key) (by omega)
      simp only [core.slice.iter.IteratorSliceIter.next_cons, rk, rp, bind_ok]
      exact ⟨_, rfl, ⟨pre ++ [g], by simp [split], by show keys'.val.map _ = _; rw [ep]; simp [written, ek]⟩, by simp⟩
  exact total walk trivial

/-! ## What a reply lends -/

/-- The contexts that a reply computed and gave in full. -/
def Offered (r : context.Response) (computed : List Std.Usize) : List context.Context :=
  (computed.filterMap fun i => r.contexts.val[i.val]?).filter fun c => !c.descendants_omitted

theorem offered_mem {r : context.Response} {computed : List Std.Usize} {c : context.Context} (h : c ∈ Offered r computed) :
    c ∈ r.contexts.val ∧ c.descendants_omitted = false := by
  obtain ⟨h, whole⟩ := List.mem_filter.mp h
  obtain ⟨i, _, at_⟩ := List.mem_filterMap.mp h
  exact ⟨List.mem_of_getElem? at_, by simpa using whole⟩

/-- `p` states what this context states, over its own key table. It names no spelling the context was asked under. -/
structure Lends (o : server.QueryOutput) (c : context.Context) (p : server.cache.SharedProof) : Prop where
  basis : p.basis = o.basis
  anchor : p.anchor = c.anchor
  expires : p.expires = o.proof_expiry
  claims : List.Forall₂ (Moved o.response.key_sets.val p.key_sets.val) c.claims.val p.claims.val
  table : Table p.key_sets.val
  kept : ∀ s ∈ p.key_sets.val, ∃ f ∈ o.response.key_sets.val, f.keys = s.keys

/-- A reply whose contexts read their keys from its table. -/
structure Whole (o : server.QueryOutput) : Prop where
  inside : ∀ i ∈ o.computed.val, i.val < o.response.contexts.val.length
  table : Table o.response.key_sets.val
  keyed : ∀ c ∈ o.response.contexts.val, ∀ g ∈ c.claims.val, ∃ s ∈ o.response.key_sets.val, s.id = g.key_set
  room : ∀ c ∈ o.response.contexts.val, c.claims.val.length + 1 < UScalarTy.Usize.size

theorem shared_proofs_exact (o : server.QueryOutput) (whole : Whole o) :
    ∃ out, server.cache.QueryOutput.shared_proofs o = .ok out ∧
      if o.basis.bytes.val = [] then out.val = [] else List.Forall₂ (Lends o) (Offered o.response o.computed.val) out.val := by
  unfold server.cache.QueryOutput.shared_proofs
  simp only [textIsEmpty, bind_ok]
  by_cases blank : o.basis.bytes.val = []
  · simp only [blank, decide_true, ite_true]; exact ⟨_, rfl, rfl⟩
  simp only [blank, decide_false, Bool.false_eq_true, ite_false, alloc.vec.Vec.deref_eq, core.slice.Slice.iter, bind_ok]
  have walk : ⦃⌜True⌝⦄ server.cache.QueryOutput.shared_proofs_loop ⟨o.computed.val⟩ o.response o.basis o.proof_expiry
      (alloc.vec.Vec.new server.cache.SharedProof)
      ⦃⇓ out => ⌜List.Forall₂ (Lends o) (Offered o.response o.computed.val) out.val⌝⦄ := by
    refine loop_total (σ := core.slice.iter.Iter Std.Usize × alloc.vec.Vec server.cache.SharedProof)
      (fun s => ∃ pre, o.computed.val = pre ++ s.1.remaining ∧ s.2.val.length ≤ pre.length ∧
        List.Forall₂ (Lends o) (Offered o.response pre) s.2.val)
      (fun s => s.1.remaining.length) _ ?_ _ ⟨[], rfl, Nat.le_refl _, .nil⟩ (by simp [LoopBound.steps])
    rintro ⟨⟨rest⟩, proofs⟩ ⟨pre, split, few, lent⟩
    dsimp only at split few lent
    refine total_iff.mpr fun _ => ?_
    unfold server.cache.QueryOutput.shared_proofs_loop.body
    cases rest with
    | nil =>
      simp only [core.slice.iter.IteratorSliceIter.next_nil, bind_ok]
      rw [List.append_nil] at split
      exact ⟨_, rfl, by rw [split]; exact lent⟩
    | cons i rest =>
      have mi : i ∈ o.computed.val := by rw [split]; simp
      have here := List.getElem?_eq_getElem (whole.inside i mi)
      generalize o.response.contexts.val[i.val]'(whole.inside i mi) = c at here
      have mc := List.mem_of_getElem? here
      have len := congrArg List.length split
      simp only [List.length_append, List.length_cons] at len
      have bound := o.computed.bound
      have more : Offered o.response (pre ++ [i]) = Offered o.response pre ++ (if c.descendants_omitted then [] else [c]) := by
        unfold Offered
        rw [List.filterMap_append, List.filter_append]
        congr 1
        cases h : c.descendants_omitted <;> simp [here, h]
      simp only [core.slice.iter.IteratorSliceIter.next_cons, ProjectionMerge.known here, bind_ok]
      cases h : c.descendants_omitted with
      | true =>
        simp only [ite_true]
        refine ⟨_, rfl, ⟨pre ++ [i], by simp [split], by simp; omega, ?_⟩, by simp⟩
        rw [more, h]; simpa using lent
      | false =>
        obtain ⟨claims, sets, run, each, table, _, _, kept⟩ := renumber_exact c.claims o.response.key_sets (alloc.vec.Vec.new context.KeySet)
          .nil whole.table.sorted (whole.keyed c mc) (by have := whole.room c mc; simp only [alloc.vec.Vec.new_val, List.length_nil]; omega)
        obtain ⟨proofs', rp, ep⟩ := total (push_spec proofs ⟨o.basis, c.anchor, claims, sets, o.proof_expiry⟩) (by omega)
        simp only [Bool.false_eq_true, ite_false, alloc.vec.Vec.deref_eq, run, textClone, nameClone, rp, bind_ok]
        refine ⟨_, rfl, ⟨pre ++ [i], by simp [split], by show proofs'.val.length ≤ _; rw [ep]; simp; omega, ?_⟩, by simp⟩
        show List.Forall₂ _ _ proofs'.val
        rw [more, h, ep]
        exact List.rel_append lent (.cons ⟨rfl, rfl, rfl, each, table, fun s m => ((kept s m).resolve_left (by simp)).2⟩ .nil)
  obtain ⟨out, run, law⟩ := total walk trivial
  exact ⟨out, run, by simpa only [blank, ite_false] using law⟩

/-- **What a reply lends is true.** It states what a projection of its anchor from the same rules would. -/
theorem Listed.lends {catalog rules boundaries profile budget} {pools : List Pool} {o : server.QueryOutput} {c p}
    (l : Listed catalog rules boundaries profile budget pools o.response.contexts.val o.response.key_sets.val)
    (names : ∀ g ∈ pools, Canonical g.1) (short : o.response.key_sets.val.length < 2 ^ 31)
    (offered : c ∈ Offered o.response o.computed.val) (lent : Lends o c p) : Truthful catalog rules boundaries profile budget p := by
  obtain ⟨mc, whole⟩ := offered_mem offered
  obtain ⟨g, mg, d, _⟩ : ∃ g ∈ pools, Described catalog rules boundaries g.1 profile budget o.response.key_sets.val c ∧
      c.requested_anchors = g.2 := by
    have each := l.each
    clear l names offered whole lent
    generalize o.response.contexts.val = cs at each mc
    induction each with
    | nil => exact absurd mc List.not_mem_nil
    | cons h _ ih =>
      rcases List.mem_cons.mp mc with rfl | m
      · exact ⟨_, List.mem_cons_self, h⟩
      · obtain ⟨g, mg, h⟩ := ih m
        exact ⟨g, List.mem_cons_of_mem _ mg, h⟩
  have here : p.anchor = g.1 := lent.anchor.trans d.here
  have told := renumbered d l.table short lent.claims (alloc.vec.Vec.new _)
  refine ⟨here ▸ names g mg, ?_, lent.table, ?_, ?_⟩
  · rw [whole, ← lent.anchor] at told
    rw [here] at told ⊢
    exact told
  · refine Nat.lt_of_le_of_lt ?_ short
    have sub : p.key_sets.val.map (·.keys) ⊆ o.response.key_sets.val.map (·.keys) := fun k m => by
      obtain ⟨s, ms, rfl⟩ := List.mem_map.mp m
      obtain ⟨f, mf, e⟩ := lent.kept s ms
      exact e ▸ List.mem_map_of_mem mf
    simpa using (List.subperm_of_subset lent.table.once sub).length_le
  · rw [← lent.claims.length_eq]; exact l.few c mc

#print axioms Inputs.text_inj
#print axioms basis_exact
#print axioms key_tells
#print axioms entry_keys_exact
#print axioms shared_proofs_exact
#print axioms Listed.lends
end AuthzProof.ProofBasis
