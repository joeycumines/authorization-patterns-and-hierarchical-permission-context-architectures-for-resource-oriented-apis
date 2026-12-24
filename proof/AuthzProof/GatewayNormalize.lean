module
public import AuthzProof.GatewayBody
public import AuthzProof.GatewayRoute
public import AuthzProof.GatewayHeaders
public import AuthzProof.BinderJson

/-! `Gateway::normalize`, whole: a REST request becomes one ProtoJSON call
    exactly when its route, headers, query and body say that call, and is
    refused in every other case. -/
@[expose] public section
open Aeneas.Bounded authz Std.Do request.gateway
set_option linter.deprecated.syntax false
set_option autoImplicit false
namespace AuthzProof.Transcoding
open SchemaRules Grants Triple

/-- The query of a target, empty when there is none. -/
def QueryOf (target : List Std.U8) (ps : List (Str × Str)) : Prop := ∃ path query, Cut target question path query ∧ Query (query.getD []) ps

/-- The message that a request says, as a document: the body, then the path
    variables, then the query parameters. -/
structure Says (g : Gateway) (verb : HttpMethod) (target body : List Std.U8) (t : Tree) : Prop where
  parts : ∃ captures query start bound, Captured g verb target captures ∧ QueryOf target query ∧ Started g.body body start ∧
    Merged g.catalog.schema g.method.input none captures (start, []) bound ∧ Merged g.catalog.schema g.method.input (some g.body) query (bound, []) t

/-- The call that a request becomes. -/
structure Normalized (g : Gateway) (verb : HttpMethod) (target body : List Std.U8) (headers : List Header) (r : GatewayRequest) : Prop where
  says : ∃ t, Says g verb target body t ∧ r.call.body.val = write t
  fits : r.call.body.val.length ≤ 4194304
  decodes : ∃ m, Binder.JsonBody g.catalog.schema g.method r.call.body m
  rpc : r.call.rpc = g.method.rpc
  encoding : r.call.encoding = .ProtoJson
  metadata : Metadata headers r.metadata.val

theorem Query.unique {raw a b} (h : Query raw a) (k : Query raw b) : a = b := by
  unfold Query at h k
  split at h
  · rename_i e; rw [ite_eq_left e] at k; rw [h, k]
  · rename_i e; rw [ite_eq_right e] at k
    generalize raw.splitOn ampersand = xs at h k
    induction h generalizing b with
    | nil => cases k; rfl
    | cons x _ ih => cases k with | cons y k => rw [x.unique y, ih k]

theorem QueryOf.unique {target a b} (h : QueryOf target a) (k : QueryOf target b) : a = b := by
  obtain ⟨_, _, c, q⟩ := h; obtain ⟨_, _, d, r⟩ := k
  obtain ⟨rfl, rfl⟩ := c.unique d
  exact q.unique r

theorem Says.unique {g verb target} {body : Slice Std.U8} {t u} (h : Says g verb target body.val t) (k : Says g verb target body.val u) : t = u := by
  obtain ⟨_, _, _, _, a, b, c, d, e⟩ := h.parts
  obtain ⟨_, _, _, _, a', b', c', d', e'⟩ := k.parts
  cases a.unique a'; cases b.unique b'; cases c.unique c'; cases d.unique d'
  exact e.unique e'

/-! ## Sizes -/

theorem piece_short {sep : Std.U8} {raw p : List Std.U8} (m : p ∈ raw.splitOn sep) : p.length ≤ raw.length := by
  have back : [sep].intercalate (raw.splitOn sep) = raw := List.intercalate_splitOn _
  have := joined_part (sep := sep) p m
  rwa [back] at this

theorem QueryPair.short {raw p} (h : QueryPair raw p) : p.1.bytes.val.length ≤ raw.length ∧ p.2.bytes.val.length ≤ raw.length := by
  obtain ⟨key, value, c, a, b⟩ := h.spelled
  have left := a.length; have right := b.length
  cases value with
  | none =>
    have right : p.2.bytes.val.length ≤ 0 := right
    rw [c.1]; omega
  | some v =>
    have right : p.2.bytes.val.length ≤ v.length := right
    rw [c.1]; simp; omega

theorem paired_length {α β : Type} {R : α → β → Prop} {xs ys} (h : List.Forall₂ R xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem Query.short {raw ps} (h : Query raw ps) : ps.length ≤ raw.length + 1 ∧ ∀ p ∈ ps, p.1.bytes.val.length ≤ raw.length ∧ p.2.bytes.val.length ≤ raw.length := by
  unfold Query at h
  split at h
  · rw [h]; simp
  · refine ⟨by rw [← paired_length h]; exact split_count _ _, fun p m => ?_⟩
    have : ∃ x ∈ raw.splitOn ampersand, QueryPair x p := by
      generalize raw.splitOn ampersand = xs at h
      induction h with
      | nil => cases m
      | cons one _ ih =>
        rcases List.mem_cons.mp m with rfl | m
        · exact ⟨_, by simp, one⟩
        · obtain ⟨x, i, h⟩ := ih m; exact ⟨x, by simp [i], h⟩
    obtain ⟨x, i, h⟩ := this
    have := piece_short i; have := h.short; omega

theorem QueryOf.short {target ps} (h : QueryOf target ps) : ps.length ≤ target.length + 1 ∧ ∀ p ∈ ps, p.1.bytes.val.length ≤ target.length ∧ p.2.bytes.val.length ≤ target.length := by
  obtain ⟨path, query, c, q⟩ := h
  have := q.short
  have le : (query.getD []).length ≤ target.length := by
    cases query with
    | none => simp
    | some v => rw [c.1]; simp; omega
  exact ⟨by omega, fun p m => by have := this.2 p m; omega⟩

theorem Routed.short {fs ss bs} (h : Routed fs ss bs) : bs.length ≤ fs.length ∧ ∀ p ∈ bs, (∃ f ∈ fs, p.1 = f.name) ∧ p.2.bytes.val.length ≤ weight ss := by
  induction h with
  | nil => simp
  | @skip f fs ss tk r bs _ takes _ ih =>
    have := takes.split; subst this
    rw [weight_append]
    refine ⟨by simp only [List.length_cons]; omega, fun p m => ?_⟩
    obtain ⟨⟨f, i, e⟩, l⟩ := ih.2 p m
    exact ⟨⟨f, by simp [i], e⟩, by omega⟩
  | @bind f fs ss tk r bs v _ takes e _ ih =>
    have := takes.split; subst this
    rw [weight_append]
    refine ⟨by simp only [List.length_cons]; omega, fun p m => ?_⟩
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨⟨f, by simp, rfl⟩, by have := joined_length tk; change v.bytes.val.length ≤ _; rw [e]; omega⟩
    · obtain ⟨⟨f, i, e⟩, l⟩ := ih.2 p m
      exact ⟨⟨f, by simp [i], e⟩, by omega⟩

/-- A route whose template and field names have at most `2 ^ 32` bytes. The
    size of a template bounds what a match can hold. -/
structure Fitting (g : Gateway) : Prop where
  fields : g.fields.val.length ≤ 2 ^ 32
  names : ∀ f ∈ g.fields.val, Live f.name.bytes.val
  suffix : ∀ s, g.suffix = some s → Live s.bytes.val
  titles : Titled (2 ^ 32) g.catalog.schema
  body : ∀ f, g.body = some f → f.bytes.val.length ≤ 2 ^ 32

/-- **`normalize` is exact.** It returns a call exactly when the request says
    that call, and in every other case it returns an error. -/
theorem normalize_accepts (g : Gateway) [NameTables.Indexed g.catalog.schema] (verb : HttpMethod) (target : Str) (body : Slice Std.U8) (headers : Slice Header) (fit : Fitting g)
    (live : ∀ h ∈ headers.val, h.1.bytes.val.length ≤ Capacity.isizeMax) :
    Accepts (g.normalize verb target body headers) (Normalized g verb target.bytes.val body.val headers.val) := by
  have wide : 2 ^ 45 < UScalarTy.Usize.size := by decide
  unfold Gateway.normalize
  obtain ⟨o, run, caps⟩ := captures_finds g verb target fit.suffix
  rw [run, bind_ok]
  cases o with
  | none =>
    refine .err fun r h => ?_
    obtain ⟨t, s, _⟩ := h.says
    obtain ⟨captures, _, _, _, a, _⟩ := s.parts
    obtain ⟨_, _, _, ts, _, routed⟩ := a.reads
    have := routed.short.1; have := fit.fields
    cases (caps ⟨captures, by omega⟩).mpr a
  | some captures =>
  have cap := (caps captures).mp rfl
  have small : target.bytes.val.length ≤ 4194304 := cap.size
  dsimp only
  obtain ⟨o, run, metas⟩ := metadata_finds headers live
  rw [run, bind_ok]
  cases o with
  | none => exact .err fun r h => by cases (metas r.metadata).mpr h.metadata
  | some metadata =>
  have meta_ := (metas metadata).mp rfl
  dsimp only
  rw [core.str.Str.as_bytes, bind_ok]
  obtain ⟨mark, run, first⟩ := find_byte_first target.bytes question
  rw [show find_byte target.bytes (⟨63, by decide⟩ : Std.U8) = .ok mark from run, bind_ok]
  have cut := first.cut
  have le := first.1
  -- Both ways to find the query give the same bytes to the rest.
  suffices tail : ∀ raw : Slice Std.U8, raw.val = (if mark.val < target.bytes.val.length then some (target.bytes.val.drop (mark.val + 1)) else none).getD [] →
      Accepts (do
        let o2 ← query_pairs raw
        match o2 with
        | none => Result.ok (core.result.Result.Err GatewayError.InvalidQuery)
        | some query =>
          let r ← parse_body g.body body
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val =>
            let s := alloc.vec.Vec.deref captures
            let (r1, val1) ← merge g.catalog.schema g.method val s (none : Option (Option alloc.string.String))
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf1 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let s1 := alloc.vec.Vec.deref query
              let (r2, val2) ← merge g.catalog.schema g.method val1 s1 (some g.body)
              let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
              match cf2 with
              | core.ops.control_flow.ControlFlow.Continue _ =>
                let r3 ← render val2
                let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
                match cf3 with
                | core.ops.control_flow.ControlFlow.Continue val3 =>
                  let s2 := alloc.vec.Vec.deref val3
                  let r4 ← request.json.decode g.catalog.schema g.method s2
                  match r4 with
                  | core.result.Result.Ok _ =>
                    let s3 ← alloc.string.String.clone g.method.rpc
                    Result.ok (core.result.Result.Ok { call := { rpc := s3, encoding := request.Encoding.ProtoJson, body := val3 }, metadata })
                  | core.result.Result.Err _ => Result.ok (core.result.Result.Err GatewayError.MalformedBody)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual GatewayRequest (core.convert.FromSame GatewayError) residual
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual GatewayRequest (core.convert.FromSame GatewayError) residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual GatewayRequest (core.convert.FromSame GatewayError) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual GatewayRequest (core.convert.FromSame GatewayError) residual)
        (Normalized g verb target.bytes.val body.val headers.val) by
    by_cases last : mark = target.bytes.len
    · rw [ite_eq_left last]
      have e : mark.val = target.bytes.val.length := by rw [last, Slice.len_val]
      obtain ⟨_, raw, split, _, h⟩ := split_bytes target.bytes mark le
      rw [split, bind_ok]
      exact tail raw (by rw [ite_eq_right (by omega), h, e, List.drop_length]; rfl)
    · rw [ite_eq_right last]
      have lt : mark.val < target.bytes.val.length := by
        have : mark.val ≠ target.bytes.val.length := fun e => last (UScalar.val_inj (by rw [e, Slice.len_val]))
        omega
      let next : Std.Usize := ⟨mark.val + 1, by omega⟩
      rw [advance_known mark next rfl, bind_ok]
      obtain ⟨_, raw, split, _, h⟩ := split_bytes target.bytes next (by dsimp [next]; omega)
      rw [split, bind_ok]
      exact tail raw (by rw [ite_eq_left lt, h]; rfl)
  intro raw spelled
  have short : raw.val.length ≤ 4194304 := by
    rw [spelled]; split
    · simp; omega
    · simp
  obtain ⟨o, run, queries⟩ := query_finds raw (by omega)
  rw [run, bind_ok]
  have queryOf {q : List (Str × Str)} (h : QueryOf target.bytes.val q) : Query raw.val q := by
    obtain ⟨_, _, c, q⟩ := h
    obtain ⟨_, rfl⟩ := c.unique cut
    rwa [spelled]
  cases o with
  | none =>
    refine .err fun r h => ?_
    obtain ⟨t, s, _⟩ := h.says
    obtain ⟨_, q, _, _, _, b, _⟩ := s.parts
    have := b.short.1
    cases (queries ⟨q, by omega⟩).mpr (queryOf b)
  | some query =>
  have qs : QueryOf target.bytes.val query.val := ⟨_, _, cut, by rw [← spelled]; exact (queries query).mp rfl⟩
  dsimp only
  obtain ⟨r, run, res⟩ := body_exact g.body body
  rw [run, bind_ok]
  rcases res with ⟨doc, t₀, rfl, start, whole, tame, size⟩ | ⟨⟨e, rfl⟩, no⟩
  case inr =>
    refine .err fun r h => ?_
    obtain ⟨t, s, _⟩ := h.says
    obtain ⟨_, _, _, _, _, _, c, _⟩ := s.parts; exact no _ c
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  obtain ⟨path, after, front, segs, path_, routed⟩ := cap.reads
  have inside : path.length ≤ target.bytes.val.length := by
    cases after with
    | none => rw [front.1]; simp; omega
    | some v => rw [front.1]; simp; omega
  have rs := routed.short
  have fs := fit.fields
  obtain ⟨r, doc₁, run, res⟩ := merge_exact g.catalog.schema g.method none (alloc.vec.Vec.deref captures) doc (fun p m => by
    obtain ⟨⟨f, i, e⟩, _⟩ := rs.2 p m; rw [e]; exact fit.names f i) whole (by change _ + 65 * captures.val.length + 70 < _; omega)
  rw [run, bind_ok]
  rcases res with ⟨t₁, rfl, merged₁, whole₁, size₁⟩ | ⟨⟨e, rfl⟩, no⟩
  case inr =>
    refine .err fun r h => ?_
    obtain ⟨t, s, _⟩ := h.says
    obtain ⟨_, _, _, _, a, _, c, d, _⟩ := s.parts
    cases a.unique cap; cases c.unique start; exact no _ d
  simp only [bind_ok]
  have qshort := qs.short
  have size₁ : doc₁.nodes.val.length ≤ doc.nodes.val.length + 65 * captures.val.length := size₁
  obtain ⟨r, doc₂, run, res⟩ := merge_exact g.catalog.schema g.method (some g.body) (alloc.vec.Vec.deref query) doc₁ (fun p m => by
    have := (qshort.2 p m).1; exact Nat.le_trans this (Nat.le_trans small (by decide))) whole₁ (by change _ + 65 * query.val.length + 70 < _; omega)
  rw [run, bind_ok]
  rcases res with ⟨t₂, rfl, merged₂, whole₂, size₂⟩ | ⟨⟨e, rfl⟩, no⟩
  case inr =>
    refine .err fun r h => ?_
    obtain ⟨t, s, _⟩ := h.says
    obtain ⟨_, _, _, _, a, b, c, d, e⟩ := s.parts
    cases a.unique cap; cases b.unique qs; cases c.unique start; cases d.unique merged₁; exact no _ e
  simp only [bind_ok]
  have size₂ : doc₂.nodes.val.length ≤ doc₁.nodes.val.length + 65 * query.val.length := size₂
  have says : Says g verb target.bytes.val body.val t₂ := ⟨_, _, _, _, cap, qs, start, merged₁, merged₂⟩
  have tame₁ : Small (2 ^ 32) t₁ := merged₁.small fit.titles (tame _ (by decide) fit.body) fun p m => by
    have a := (rs.2 p m).2; have b := path_.weight
    omega
  have tame₂ : Small (2 ^ 32) t₂ := merged₂.small fit.titles tame₁ fun p m => by have := (qshort.2 p m).2; omega
  obtain ⟨r, run, texts⟩ := render_accepts doc₂ (by decide : 2 ^ 32 ≤ 2 ^ 58) tame₂ whole₂ (by omega)
  rw [run, bind_ok]
  cases r with
  | Err e =>
    refine .err fun r h => ?_
    obtain ⟨t, s, e⟩ := h.says
    cases s.unique says; cases (texts _).mpr ⟨e, h.fits⟩
  | Ok out =>
  have text := (texts out).mp rfl
  simp only [bind_ok]
  have back {r} (h : Normalized g verb target.bytes.val body.val headers.val r) : r = ⟨⟨g.method.rpc, .ProtoJson, out⟩, metadata⟩ := by
    obtain ⟨t, s, e⟩ := h.says
    cases s.unique says
    have a : r.call.body = out := Slice.val_inj (e.trans text.1.symm)
    have b : r.metadata = metadata := Option.some.inj ((metas r.metadata).mpr h.metadata).symm
    obtain ⟨⟨_, _, _⟩, _⟩ := r
    cases h.rpc; cases h.encoding; cases a; cases b; rfl
  obtain ⟨r, run, _⟩ := Triple.total (DecodedSound.json_spec g.catalog.schema g.method out) trivial
  have reads (m) : Binder.JsonBody g.catalog.schema g.method out m ↔ r = .Ok m := by
    refine (ProtoJson.decode_accepts_iff g.catalog.schema g.method out m).symm.trans ?_
    rw [run, Result.ok.injEq]
  rw [show request.json.decode g.catalog.schema g.method (alloc.vec.Vec.deref out) = .ok r from run, bind_ok]
  cases r with
  | Err e =>
    refine .err fun r h => ?_
    obtain ⟨m, d⟩ := h.decodes
    rw [back h] at d; cases (reads m).mp d
  | Ok m =>
    simp only [textClone, bind_ok]
    exact .ok fun r => ⟨back, fun h => h ▸ ⟨⟨_, says, text.1⟩, text.2, ⟨m, (reads m).mpr rfl⟩, rfl, rfl, meta_⟩⟩

#print axioms normalize_accepts
end AuthzProof.Transcoding
