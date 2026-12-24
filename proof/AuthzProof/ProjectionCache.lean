module
public import AuthzProof.ProjectionServer
public import AuthzProof.FencingIdentity

/-! §3.8, shared proofs. The storage key spells every input a proof depends on,
    each with its length, so two keys agree only when all of those inputs do.
    A proof that comes back under its own key is therefore the projection this
    pin would have computed, stamped for this session and no longer lived. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
set_option linter.deprecated.syntax false

namespace AuthzProof.ProjectionCache
open Gives Freshness FreshnessComplete ProjectionServer ProjectionAnswer ProjectionAnchors ProjectionContext ContextProjectionAnchors
open Hierarchy PlanNames NameOrder Triple Enforcement ContextWire

/-! ## Spelling a key -/

def Part (s : Bytes) : Bytes := DecimalBytesSpec s.length ++ Colon :: s

theorem decimal_value (n : Nat) : DigitValue (DecimalBytesSpec n) = n := by
  by_cases z : n = 0
  · subst z; rw [decimalBytesSpec_zero]; decide
  · rw [decimalBytesSpec_pos z]; exact (digits_mean n).1

/-- Text before the first colon is determined. -/
theorem before_colon {a b x y : Bytes} (na : Colon ∉ a) (nb : Colon ∉ b) (h : a ++ Colon :: x = b ++ Colon :: y) :
    a = b ∧ x = y := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simpa using h
    | cons c b => simp at h; exact absurd (h.1 ▸ List.mem_cons_self) nb
  | cons c a ih =>
    cases b with
    | nil => simp at h; exact absurd (h.1 ▸ List.mem_cons_self) na
    | cons d b =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨rfl, e⟩ := ih (fun m => na (List.mem_cons_of_mem _ m)) (fun m => nb (List.mem_cons_of_mem _ m)) h
      exact ⟨rfl, e⟩

theorem decimal_colon {m n : Nat} {x y : Bytes} (h : DecimalBytesSpec m ++ Colon :: x = DecimalBytesSpec n ++ Colon :: y) :
    m = n ∧ x = y := by
  obtain ⟨d, r⟩ := before_colon (decimal_no_colon m) (decimal_no_colon n) h
  exact ⟨by rw [← decimal_value m, d, decimal_value], r⟩

theorem part_inj {a b x y : Bytes} (h : Part a ++ x = Part b ++ y) : a = b ∧ x = y := by
  simp only [Part, List.append_assoc, List.cons_append] at h
  obtain ⟨len, rest⟩ := decimal_colon h
  exact List.append_inj rest len

/-- Every input a proof depends on. -/
structure Inputs where
  service : Str
  etag : Str
  revision : freshness.Revision
  principal : Str
  claims : Str
  anchor : name.Name
  profile : context.Profile
  publication : Std.U64

def Opening : Bytes := (Str.ofBytes [112, 114, 111, 111, 102, 47, 49, 58]).bytes.val

def ProfileText : context.Profile → Bytes
  | .GrantShaped => (Str.ofBytes [103, 114, 97, 110, 116]).bytes.val
  | .ScopedClaims => (Str.ofBytes [115, 99, 111, 112, 101, 100]).bytes.val

def Inputs.text (i : Inputs) : Bytes :=
  Opening ++ (DecimalBytesSpec i.publication.val ++ Colon :: (Part i.service.bytes.val ++ (Part i.etag.bytes.val ++
    (Part (TokenBytes i.revision) ++ (Part i.principal.bytes.val ++ (Part i.claims.bytes.val ++
      (Part i.anchor.path.bytes.val ++ ProfileText i.profile)))))))

/-- Equal keys, equal inputs. -/
theorem Inputs.text_inj {a b : Inputs} (h : a.text = b.text) (va : RevisionValid a.revision) (vb : RevisionValid b.revision)
    (ua : Utf8Valid a.revision.authority.bytes.val) (room : a.text.length < UScalarTy.Usize.size)
    (ca : Canonical a.anchor) (cb : Canonical b.anchor) : a = b := by
  have short : (TokenBytes a.revision).length < UScalarTy.Usize.size := by
    simp only [Inputs.text, Part, List.length_append, List.length_cons] at room; omega
  unfold Inputs.text at h
  obtain ⟨pub, h⟩ := decimal_colon (List.append_cancel_left h)
  obtain ⟨service, h⟩ := part_inj h
  obtain ⟨etag, h⟩ := part_inj h
  obtain ⟨revision, h⟩ := part_inj h
  obtain ⟨principal, h⟩ := part_inj h
  obtain ⟨claims, h⟩ := part_inj h
  obtain ⟨anchor, h⟩ := part_inj h
  have text {x y : Str} (e : x.bytes.val = y.bytes.val) : x = y := by
    cases x; cases y; exact congrArg _ (Slice.val_inj e)
  have profile : a.profile = b.profile := by
    revert h; cases a.profile <;> cases b.profile <;> simp [ProfileText, Str.ofBytes]
  have rev := shared_reference_revision va vb ua short revision
  have name := name_inj ca cb anchor
  have service := text service
  have etag := text etag
  have principal := text principal
  have claims := text claims
  have pub := UScalar.val_inj pub
  clear va vb ua ca cb room short h revision anchor
  cases a; cases b
  dsimp only at *
  subst_vars; rfl

/-! ## Writing it -/

private theorem component_exact (key part : Str)
    (room : key.bytes.val.length + (Part part.bytes.val).length < UScalarTy.Usize.size) :
    ∃ out, server.cache.component key part = .ok out ∧ out.bytes.val = key.bytes.val ++ Part part.bytes.val := by
  simp only [Part, List.length_append, List.length_cons] at room
  obtain ⟨i, ri, ei⟩ : ∃ i, core.str.Str.len part = .ok i ∧ i.val = part.bytes.val.length := ⟨_, rfl, by simp⟩
  have cast : (UScalar.cast .U64 i).val = part.bytes.val.length := by
    rw [UScalar.cast_val_of_lt _ (by rw [ei]; exact part.bytes.bound), ei]
  obtain ⟨a, _, ra, rfl, la⟩ := push_number key (UScalar.cast .U64 i) (by rw [cast]; omega)
  have la := (la a).mpr rfl
  rw [cast] at la
  obtain ⟨b, rb, lb⟩ := Text.append a (Str.ofBytes [58]) (by rw [la]; simp [Str.ofBytes]; omega)
  obtain ⟨c, rc, lc⟩ := Text.append b part (by rw [lb, la]; simp [Str.ofBytes]; omega)
  refine ⟨c, by simp only [server.cache.component, ri, lift, ra, rb, rc, bind_ok], ?_⟩
  rw [lc, lb, la]
  simp only [Part, List.append_assoc]
  rfl

/-- §3.8: every component must be present, or the cache is bypassed. -/
def Present (i : Inputs) : Prop :=
  i.service.bytes.val ≠ [] ∧ i.etag.bytes.val ≠ [] ∧ i.principal.bytes.val ≠ [] ∧ i.claims.bytes.val ≠ []

theorem encode_exact (i : Inputs) (room : i.text.length < UScalarTy.Usize.size) :
    ∃ out, server.cache.encode i.service i.etag i.principal i.anchor i.profile i.publication ⟨i.revision, i.claims⟩ = .ok out ∧
      match out with
      | none => ¬ Present i
      | some key => Present i ∧ key.bytes.val = i.text := by
  unfold server.cache.encode
  have blank (s : Str) : core.str.Str.is_empty s = .ok (decide (s.bytes.val = [])) := textIsEmpty s
  simp only [blank, bind_ok]
  by_cases a : i.service.bytes.val = []
  · simp only [a, decide_true, ite_true]; exact ⟨_, rfl, fun h => h.1 a⟩
  by_cases b : i.etag.bytes.val = []
  · simp only [a, b, decide_true, decide_false, ite_true, Bool.false_eq_true, ite_false]; exact ⟨_, rfl, fun h => h.2.1 b⟩
  by_cases c : i.principal.bytes.val = []
  · simp only [a, b, c, decide_true, decide_false, ite_true, Bool.false_eq_true, ite_false]; exact ⟨_, rfl, fun h => h.2.2.1 c⟩
  by_cases d : i.claims.bytes.val = []
  · simp only [a, b, c, d, decide_true, decide_false, ite_true, Bool.false_eq_true, ite_false]; exact ⟨_, rfl, fun h => h.2.2.2 d⟩
  have present : Present i := ⟨a, b, c, d⟩
  simp only [Inputs.text, List.length_append, List.length_cons] at room
  obtain ⟨k1, _, r1, rfl, l1⟩ := push_number (Str.ofBytes [112, 114, 111, 111, 102, 47, 49, 58]) i.publication
    (by show Opening.length + _ < _; omega)
  have l1 : k1.bytes.val = Opening ++ DecimalBytesSpec i.publication.val := (l1 k1).mpr rfl
  obtain ⟨k2, r2, l2⟩ := Text.append k1 (Str.ofBytes [58]) (by rw [l1, List.length_append]; show _ + 1 < _; omega)
  have l2 : k2.bytes.val = Opening ++ DecimalBytesSpec i.publication.val ++ [Colon] := by rw [l2, l1]; rfl
  obtain ⟨k3, r3, l3⟩ := component_exact k2 i.service (by simp only [l2, List.length_append, List.length_singleton]; omega)
  obtain ⟨k4, r4, l4⟩ := component_exact k3 i.etag (by simp only [l3, l2, List.length_append, List.length_singleton]; omega)
  obtain ⟨token, _, rt, rfl, lt⟩ := revision_to_token i.revision
    (by have : (TokenBytes i.revision).length ≤ (Part (TokenBytes i.revision)).length := by simp [Part]; omega
        omega)
  have lt : (token : Str).bytes.val = TokenBytes i.revision := (lt token).mpr rfl
  obtain ⟨k5, r5, l5⟩ := component_exact k4 token (by simp only [lt, l4, l3, l2, List.length_append, List.length_singleton]; omega)
  obtain ⟨k6, r6, l6⟩ := component_exact k5 i.principal
    (by simp only [lt, l5, l4, l3, l2, List.length_append, List.length_singleton]; omega)
  obtain ⟨k7, r7, l7⟩ := component_exact k6 i.claims
    (by simp only [lt, l6, l5, l4, l3, l2, List.length_append, List.length_singleton]; omega)
  obtain ⟨k8, r8, l8⟩ := component_exact k7 i.anchor.path
    (by simp only [lt, l7, l6, l5, l4, l3, l2, List.length_append, List.length_singleton]; omega)
  have last (tag : Str) (e : tag.bytes.val = ProfileText i.profile) :
      ∃ key, alloc.string.String.push_str k8 tag = .ok key ∧ key.bytes.val = i.text := by
    obtain ⟨k9, r9, l9⟩ := Text.append k8 tag
      (by simp only [e, l8, lt, l7, l6, l5, l4, l3, l2, List.length_append, List.length_singleton]; omega)
    refine ⟨k9, r9, ?_⟩
    simp only [l9, e, l8, lt, l7, l6, l5, l4, l3, l2, Inputs.text, List.append_assoc, List.cons_append, List.nil_append]
  have view : freshness.SnapshotToken.as_str token = .ok (token : Str) := rfl
  have spelled : name.Name.as_str i.anchor = .ok i.anchor.path := rfl
  simp only [a, b, c, d, decide_false, Bool.false_eq_true, ite_false, alloc.string.String.from_str, r1, r2, r3, r4, rt, view,
    r5, r6, r7, spelled, r8, bind_ok]
  cases p : i.profile with
  | GrantShaped =>
    obtain ⟨key, run, e⟩ := last (Str.ofBytes [103, 114, 97, 110, 116]) (by rw [p]; rfl)
    simp only [run, bind_ok]; exact ⟨_, rfl, present, e⟩
  | ScopedClaims =>
    obtain ⟨key, run, e⟩ := last (Str.ofBytes [115, 99, 111, 112, 101, 100]) (by rw [p]; rfl)
    simp only [run, bind_ok]; exact ⟨_, rfl, present, e⟩

/-! ## Which proof a request is asking for -/

def Wanted (pin : server.Pin) (q : context.Query) (deps : server.cache.Dependencies) (anchor : name.Name) : Inputs :=
  ⟨q.service, pin.server.descriptor_etag, deps.revision, pin.authority.principal, deps.claims_digest, anchor,
    Negotiated pin.server.store.projection q.maximum, pin.server.store.revision⟩

/-- One canonical anchor and no notices, or no lookup at all. -/
def Delivers (pin : server.Pin) (q : context.Query) (aliases : Slice alias.Alias) (deps : server.cache.Dependencies)
    (out : Delivered) : Prop :=
  let catalog := pin.server.store.catalog
  (Budget pin.server.store.projection = none ∧ out = .Err .Disabled) ∨
  Budget pin.server.store.projection ≠ none ∧ (
    (¬ Asked catalog q aliases ∧ out = .Err .InvalidQuery) ∨
    Asked catalog q aliases ∧ (
      (¬ Alias.ValidForCatalog catalog aliases.val ∧ out = .Err .Fault) ∨
      Alias.ValidForCatalog catalog aliases.val ∧
        match out with
        | .Err e => Resolves catalog aliases q.anchors.val (.Err e)
        | .Ok hit => ∃ pools, Resolves catalog aliases q.anchors.val (.Ok pools) ∧
          match hit with
          | some (key, requested) => pin.authority.alerts.val = [] ∧ ∃ anchor, pools.val = [(anchor, requested)] ∧
              Present (Wanted pin q deps anchor) ∧ key.bytes.val = (Wanted pin q deps anchor).text
          | none => pin.authority.alerts.val ≠ [] ∨ ∀ anchor requested, pools.val = [(anchor, requested)] →
              ¬ Present (Wanted pin q deps anchor)))

theorem delivery_exact (pin : server.Pin) (q : context.Query) (aliases : Slice alias.Alias)
    (deps : server.cache.Dependencies) (anchors : ∀ n ∈ q.anchors.val, Canonical n) (targets : Targets (.Verified aliases))
    (room : ∀ n, Canonical n → (Wanted pin q deps n).text.length < UScalarTy.Usize.size) :
    ∃ out, server.cache.Pin.delivery pin q aliases deps = .ok out ∧ Delivers pin q aliases deps out := by
  let catalog := pin.server.store.catalog
  by_cases off : pin.server.store.projection = .Declarations
  · refine ⟨.Err .Disabled, by unfold server.cache.Pin.delivery; rw [off], .inl ⟨by rw [off]; rfl, rfl⟩⟩
  have on : Budget pin.server.store.projection ≠ none := by
    revert off; cases pin.server.store.projection <;> simp [Budget]
  have prof : context.Projection.profile pin.server.store.projection q.maximum =
      .ok (Negotiated pin.server.store.projection q.maximum) := by
    cases pin.server.store.projection with
    | Declarations | Direct => rfl
    | Indexed m b => cases m <;> cases q.maximum <;> rfl
  obtain ⟨admitted, rq, lq⟩ := validate_query_exact catalog q aliases anchors targets
  obtain ⟨good, rg, lg⟩ := Alias.valid_for_catalog_iff catalog aliases
  obtain ⟨pools, lp⟩ : ∃ r, Asked catalog q aliases → context.resolve_anchors catalog q.anchors aliases = .ok r ∧
      Resolves catalog aliases q.anchors.val r := by
    by_cases asked : Asked catalog q aliases
    · obtain ⟨r, h⟩ := resolve_anchors_exact catalog q.anchors aliases anchors targets
        (by have : 1026 < UScalarTy.Usize.size := by decide
            have := asked.2.2.1
            omega)
      exact ⟨r, fun _ => h⟩
    · exact ⟨.Err .Fault, fun h => absurd h asked⟩
  have run : ∃ out, (do
      let r ← context.validate_query catalog q aliases
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let b ← alias.Aliases.valid_for_catalog (alias.Aliases.Verified aliases) catalog
        if b then
          let r1 ← context.resolve_anchors catalog q.anchors aliases
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            if alloc.vec.Vec.len val1 != (⟨1, by decide⟩ : Std.Usize) then Result.ok (core.result.Result.Ok none)
            else
              let b1 ← alloc.vec.Vec.is_empty pin.authority.alerts
              if b1 then
                let (n, v) ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Pool) val1 (⟨0, by decide⟩ : Std.Usize)
                let o ← server.cache.encode val pin.server.descriptor_etag pin.authority.principal n
                  (Negotiated pin.server.store.projection q.maximum) pin.server.store.revision deps
                match o with
                | none => Result.ok (core.result.Result.Ok none)
                | some key =>
                  let v1 ← alloc.vec.CloneVec.clone name.Name.Insts.CoreCloneClone v
                  Result.ok (core.result.Result.Ok (some (key, v1)))
              else Result.ok (core.result.Result.Ok none)
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (Option (Str × alloc.vec.Vec name.Name))
              (core.convert.FromSame context.ContextError) residual
        else Result.ok (core.result.Result.Err context.ContextError.Fault)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (Option (Str × alloc.vec.Vec name.Name))
          (core.convert.FromSame context.ContextError) residual) = Result.ok out ∧ Delivers pin q aliases deps out := by
    simp only [rq, bind_ok]
    cases admitted with
    | Err e =>
      obtain ⟨rfl, no⟩ := lq
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame]
      exact ⟨_, rfl, .inr ⟨on, .inl ⟨no, rfl⟩⟩⟩
    | Ok service =>
      obtain ⟨a, rfl, b, few, d⟩ := lq
      have asked : Asked catalog q aliases := ⟨a, b, few, d⟩
      obtain ⟨rp, lp⟩ := lp asked
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, rg]
      cases good with
      | false => exact ⟨_, rfl, .inr ⟨on, .inr ⟨asked, .inl ⟨fun h => (nomatch lg.mpr h), rfl⟩⟩⟩⟩
      | true =>
        have wrap {out} (h) : Delivers pin q aliases deps out := .inr ⟨on, .inr ⟨asked, .inr ⟨lg.mp rfl, h⟩⟩⟩
        simp only [ite_true, rp, bind_ok]
        cases pools with
        | Err e =>
          simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame, bind_ok]
          exact ⟨_, rfl, wrap lp⟩
        | Ok pools =>
          simp only [bind_ok]
          by_cases one : pools.val.length = 1
          case neg =>
            have : (alloc.vec.Vec.len pools != (⟨1, by decide⟩ : Std.Usize)) = true := by
              simp only [bne_iff_ne, ne_eq]
              intro e; exact one (by rw [← alloc.vec.Vec.len_val, e])
            simp only [this, ite_true]
            exact ⟨_, rfl, wrap ⟨pools, lp, .inr fun _ _ e => absurd (by rw [e]; rfl) one⟩⟩
          obtain ⟨g, eg⟩ := List.length_eq_one_iff.mp one
          obtain ⟨anchor, requested⟩ := g
          have : (alloc.vec.Vec.len pools != (⟨1, by decide⟩ : Std.Usize)) = false := by
            simp only [bne_eq_false_iff_eq]
            exact UScalar.val_inj (by rw [alloc.vec.Vec.len_val, one])
          have quiet : alloc.vec.Vec.is_empty pin.authority.alerts = .ok (decide (pin.authority.alerts.val = [])) :=
            SchemaRules.empty_known _
          simp only [this, Bool.false_eq_true, ite_false, quiet, bind_ok]
          by_cases still : pin.authority.alerts.val = []
          case neg =>
            simp only [still, decide_false, Bool.false_eq_true, ite_false]
            exact ⟨_, rfl, wrap ⟨pools, lp, .inl still⟩⟩
          have ca : Canonical anchor := (lp.2.2.2.1 (anchor, requested) (by rw [eg]; simp)).1
          have at0 := ProjectionMerge.known (v := pools) (i := ⟨0, by decide⟩) (x := (anchor, requested)) (by rw [eg]; rfl)
          obtain ⟨key, rk, lk⟩ := encode_exact (Wanted pin q deps anchor) (room anchor ca)
          simp only [Wanted] at rk
          have copy : alloc.vec.CloneVec.clone name.Name.Insts.CoreCloneClone requested = .ok requested := copy_names requested
          simp only [still, decide_true, ite_true, at0, bind_ok, rk]
          cases key with
          | none =>
            refine ⟨_, rfl, wrap ⟨pools, lp, .inr fun n v e => ?_⟩⟩
            rw [eg] at e
            cases e; exact lk
          | some key =>
            simp only [copy, bind_ok]
            exact ⟨_, rfl, wrap ⟨pools, lp, still, anchor, eg, lk⟩⟩
  obtain ⟨out, run, law⟩ := run
  refine ⟨out, ?_, law⟩
  rw [← run]
  unfold server.cache.Pin.delivery
  cases mode : pin.server.store.projection with
  | Declarations => exact absurd mode off
  | Direct | Indexed _ _ =>
    rw [mode] at prof
    simp only [prof, alloc.string.String.deref, alloc.string.String.as_str, alloc.vec.Vec.deref_eq, store.Store.impl.revision, bind_ok]
    rfl

/-! ## What an answer lends -/

/-- The inputs an answer was computed from, as the answer itself records them. -/
def Recorded (o : server.QueryOutput) (deps : server.cache.Dependencies) (anchor : name.Name) : Inputs :=
  ⟨o.response.stamp.service, o.response.stamp.descriptor_etag, deps.revision, o.principal, deps.claims_digest, anchor,
    o.response.profile, o.publication⟩

/-- Only a quiet, complete answer for one context is lent, and without the spelling
    it was asked under, its token, its subject or its session's deadline. -/
def Lends (o : server.QueryOutput) (deps : server.cache.Dependencies) : Option server.cache.SharedProof → Prop
  | some p => o.alerts.val = [] ∧ ∃ c, o.response.contexts.val = [c] ∧ c.descendants_omitted = false ∧
      Present (Recorded o deps c.anchor) ∧ p.key.bytes.val = (Recorded o deps c.anchor).text ∧
      p.profile = o.response.profile ∧ p.key_sets = o.response.key_sets ∧ p.proof_expiry = o.proof_expiry ∧
      p.contexts.val = [{c with requested_anchors := alloc.vec.Vec.new _}]
  | none => ¬ (o.alerts.val = [] ∧ ∃ c, o.response.contexts.val = [c] ∧ c.descendants_omitted = false ∧
      Present (Recorded o deps c.anchor))

theorem shared_proof_exact (o : server.QueryOutput) (deps : server.cache.Dependencies)
    (room : ∀ c ∈ o.response.contexts.val, (Recorded o deps c.anchor).text.length < UScalarTy.Usize.size) :
    ∃ p, server.cache.QueryOutput.shared_proof o deps = .ok p ∧ Lends o deps p := by
  unfold server.cache.QueryOutput.shared_proof
  have quiet : alloc.vec.Vec.is_empty o.alerts = .ok (decide (o.alerts.val = [])) := SchemaRules.empty_known _
  simp only [quiet, bind_ok]
  by_cases still : o.alerts.val = []
  case neg =>
    simp only [still, decide_false, Bool.false_eq_true, ite_false]
    exact ⟨_, rfl, fun h => still h.1⟩
  by_cases one : o.response.contexts.val.length = 1
  case neg =>
    have : (alloc.vec.Vec.len o.response.contexts != (⟨1, by decide⟩ : Std.Usize)) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro e; exact one (by rw [← alloc.vec.Vec.len_val, e])
    simp only [still, decide_true, ite_true, this]
    exact ⟨_, rfl, fun ⟨_, c, e, _⟩ => one (by rw [e]; rfl)⟩
  obtain ⟨c, ec⟩ := List.length_eq_one_iff.mp one
  have : (alloc.vec.Vec.len o.response.contexts != (⟨1, by decide⟩ : Std.Usize)) = false := by
    simp only [bne_eq_false_iff_eq]
    exact UScalar.val_inj (by rw [alloc.vec.Vec.len_val, one])
  have at0 := ProjectionMerge.known (v := o.response.contexts) (i := ⟨0, by decide⟩) (x := c) (by rw [ec]; rfl)
  simp only [still, decide_true, ite_true, this, Bool.false_eq_true, ite_false, at0, bind_ok]
  cases whole : c.descendants_omitted with
  | true =>
    simp only [ite_true]
    refine ⟨_, rfl, fun ⟨_, c', e, h, _⟩ => ?_⟩
    rw [ec] at e; cases e; rw [whole] at h; cases h
  | false =>
    obtain ⟨key, rk, lk⟩ := encode_exact (Recorded o deps c.anchor) (room c (by rw [ec]; simp))
    simp only [Recorded] at rk
    simp only [Bool.false_eq_true, ite_false, alloc.string.String.deref, alloc.string.String.as_str, bind_ok, rk]
    cases key with
    | none =>
      refine ⟨_, rfl, fun ⟨_, c', e, _, h⟩ => ?_⟩
      rw [ec] at e; cases e; exact lk h
    | some key =>
      obtain ⟨⟨w, back⟩, rb, eb, sb⟩ := total (vec_index_mut_spec o.response.contexts ⟨0, by decide⟩) (by rw [one]; decide)
      have : w = c := by have h : o.response.contexts.val[0]? = some w := eb; rw [ec] at h; exact (Option.some.inj h).symm
      subst this
      have contexts : alloc.vec.CloneVec.clone context.Context.Insts.CoreCloneClone o.response.contexts = .ok o.response.contexts :=
        copy_contexts _
      have sets : alloc.vec.CloneVec.clone context.KeySet.Insts.CoreCloneClone o.response.key_sets = .ok o.response.key_sets :=
        copy_keys _
      simp only [contexts, rb, sets, bind_ok]
      refine ⟨_, rfl, still, w, ec, whole, lk.1, lk.2, rfl, rfl, rfl, ?_⟩
      show (back _).val = _
      rw [sb, ec]; rfl

/-! ## A hit answers as a fresh projection would -/

/-- What the host's revision and claims digest promise: under equal dependencies
    the two pins hold the same declarations, rules, boundaries and strategy. -/
def Promised (origin pin : server.Pin) (deps later : server.cache.Dependencies) : Prop :=
  deps.revision = later.revision → deps.claims_digest = later.claims_digest →
  origin.authority.principal = pin.authority.principal → origin.server.descriptor_etag = pin.server.descriptor_etag →
  origin.server.store.revision = pin.server.store.revision →
  origin.server.store.catalog = pin.server.store.catalog ∧ origin.authority.rules = pin.authority.rules ∧
    Limits origin.server = Limits pin.server ∧ origin.server.store.projection = pin.server.store.projection

private theorem relabel {catalog rules boundaries anchor profile budget sets} {c : context.Context}
    (d : Described catalog rules boundaries anchor profile budget sets c) (requested : alloc.vec.Vec name.Name) :
    Described catalog rules boundaries anchor profile budget sets {c with requested_anchors := requested} :=
  ⟨d.here, d.omitted, d.once, d.keys, d.all⟩

/-- What reusing a proof returns. The shared answer needs an equal key and a live deadline, and then says what a
    projection made now would say. Every other lookup misses or reports why. -/
def Restamped (pin : server.Pin) (proof : server.cache.SharedProof) (q : context.Query) (aliases : Slice alias.Alias)
    (snapshot : context.Snapshot) (later : server.cache.Dependencies) (now : freshness.Timestamp) :
    core.result.Result (Option context.Response) server.QueryError → Prop
  | .Err e => e.alerts = pin.authority.alerts ∧
      (Delivers pin q aliases later (.Err e.kind) ∨ ∃ key requested expires, Delivers pin q aliases later (.Ok (some (key, requested))) ∧
        RestampDeadline proof snapshot expires ∧ key = proof.key ∧ EarlierInstant now expires ∧ WireToken snapshot q (.Err e.kind))
  | .Ok none => Delivers pin q aliases later (.Ok none) ∨ ∃ key requested expires,
      Delivers pin q aliases later (.Ok (some (key, requested))) ∧ RestampDeadline proof snapshot expires ∧
      ¬ (key = proof.key ∧ EarlierInstant now expires)
  | .Ok (some r) => (∃ requested, Delivers pin q aliases later (.Ok (some (proof.key, requested)))) ∧
      ∃ token expires budget, WireToken snapshot q (.Ok token) ∧ RestampDeadline proof snapshot expires ∧
      EarlierInstant now expires ∧ Asked pin.server.store.catalog q aliases ∧
      Alias.ValidForCatalog pin.server.store.catalog aliases.val ∧ Budget pin.server.store.projection = some budget ∧
      Replied pin.server.store.catalog pin.authority.rules.val q aliases (Limits pin.server)
        ⟨q.service, pin.server.descriptor_etag, pin.authority.subject, token, expires⟩
        (Negotiated pin.server.store.projection q.maximum) budget (.Ok r)

theorem restamp_exact {origin pin : server.Pin} {asked q : context.Query} {before snapshot : context.Snapshot}
    {first aliases : Slice alias.Alias} {deps later : server.cache.Dependencies} {o : server.QueryOutput}
    {proof : server.cache.SharedProof} (now : freshness.Timestamp)
    (answered : Queried origin.server origin.authority asked before first (.Ok o)) (lent : Lends o deps (some proof))
    (promise : Promised origin pin deps later)
    (anchors : ∀ n ∈ q.anchors.val, Canonical n) (targets : Targets (.Verified aliases))
    (floor : ∀ text, q.floor = some text → Utf8Valid text.bytes.val)
    (revisions : RevisionValid deps.revision ∧ RevisionValid later.revision ∧
      Utf8Valid deps.revision.authority.bytes.val)
    (room : ∀ n, Canonical n → (Wanted pin q later n).text.length < UScalarTy.Usize.size) :
    ∃ out, server.cache.Pin.restamp pin proof q aliases snapshot later now = .ok out ∧
      Restamped pin proof q aliases snapshot later now out := by
  obtain ⟨d, run, delivers⟩ := delivery_exact pin q aliases later anchors targets room
  obtain ⟨still, c, ec, whole, present, spelled, pp, ps, pe, pc⟩ := lent
  obtain ⟨out, _, go, rfl, law⟩ := restamp_delivered pin proof q aliases snapshot later now d run
    (by rw [pc]; exact List.cons_ne_nil _ _) floor
  have law := (law out).mpr rfl
  refine ⟨out, go, ?_⟩
  unfold RestampRule at law
  rcases d with (_ | ⟨key, requested⟩) | e
  · subst law; exact .inl delivers
  case Err => subst law; exact ⟨rfl, .inl delivers⟩
  obtain ⟨expires, deadline, law⟩ := law
  rcases law with ⟨⟨same, live⟩, law⟩ | ⟨miss, rfl⟩
  case inr => exact .inr ⟨key, requested, expires, delivers, deadline, miss⟩
  rcases law with ⟨kind, bad, rfl⟩ | ⟨token, r, fenced, stamped, rfl⟩
  · exact ⟨rfl, .inr ⟨key, requested, expires, delivers, deadline, same, live, bad⟩⟩
  have hit : ∃ requested, Delivers pin q aliases later (.Ok (some (proof.key, requested))) := ⟨requested, same ▸ delivers⟩
  rcases delivers with ⟨_, bad⟩ | ⟨on, ⟨_, bad⟩ | ⟨good, ⟨_, bad⟩ | ⟨valid, pools, resolved, _, anchor, only, _, written⟩⟩⟩
  · cases bad
  · cases bad
  · cases bad
  obtain ⟨budget, eb⟩ := Option.ne_none_iff_exists'.mp on
  obtain ⟨reply, _, principal, _, publication⟩ := answered
  rcases reply with ⟨_, bad⟩ | ⟨_, ⟨_, bad⟩ | ⟨_, ⟨_, _, bad⟩ | ⟨_, _, _, _, reply⟩⟩⟩
  · cases bad
  · cases bad
  · cases bad
  cases mode : Budget origin.server.store.projection with
  | none => rw [mode] at reply; cases reply
  | some spent =>
    rw [mode] at reply
    obtain ⟨old, earlier, stamp, profile, _, listed⟩ := reply
    have ca : Canonical anchor := (resolved.2.2.2.1 (anchor, requested) (by rw [only]; simp)).1
    have each := listed.each
    rw [ec] at each
    obtain ⟨g, eo, ⟨described, _⟩⟩ : ∃ g, old.val = [g] ∧ (Described origin.server.store.catalog origin.authority.rules.val
        (Limits origin.server) g.1 (Negotiated origin.server.store.projection asked.maximum) spent o.response.key_sets.val c ∧
        c.requested_anchors = g.2) := by
      generalize old.val = gs at each
      cases each with
      | cons h rest => cases rest; exact ⟨_, rfl, h⟩
    have cc : Canonical c.anchor := by
      rw [described.here]
      exact (earlier.2.2.2.1 g (by rw [eo]; simp)).1
    have equal : Recorded o deps c.anchor = Wanted pin q later anchor :=
      Inputs.text_inj (by rw [← spelled, ← written, same]) revisions.1 revisions.2.1 revisions.2.2
        (by rw [← spelled]; exact proof.key.bytes.bound) cc ca
    simp only [Recorded, Wanted, Inputs.mk.injEq] at equal
    obtain ⟨_, etag, revision, who, claims, here, shape, edition⟩ := equal
    rw [stamp] at etag
    obtain ⟨cat, rules, limits, strategy⟩ := promise revision claims (principal ▸ who) etag (publication ▸ edition)
    rw [strategy, eb] at mode
    cases mode
    obtain ⟨st, sp, sk, sd, w, tail, first, contexts⟩ := stamped
    rw [pc] at first
    cases first
    refine ⟨hit, token, expires, budget, fenced, deadline, live, good, valid, eb, pools, resolved, st, by rw [sp, pp, shape], sd, ?_⟩
    have described : Described pin.server.store.catalog pin.authority.rules.val (Limits pin.server) anchor
        (Negotiated pin.server.store.projection q.maximum) budget o.response.key_sets.val c := by
      rw [← cat, ← rules, ← limits, ← shape, ← here, profile, described.here]
      exact described
    rw [only, contexts, sk, ps]
    refine ⟨.cons ⟨relabel described requested, rfl⟩ .nil, listed.table, fun s m => ?_⟩
    obtain ⟨c', mc, h⟩ := listed.used s m
    rw [ec] at mc
    cases List.mem_singleton.mp mc
    exact ⟨_, List.mem_cons_self, h⟩

#print axioms encode_exact
#print axioms Inputs.text_inj
#print axioms delivery_exact
#print axioms shared_proof_exact
#print axioms restamp_exact
end AuthzProof.ProjectionCache
