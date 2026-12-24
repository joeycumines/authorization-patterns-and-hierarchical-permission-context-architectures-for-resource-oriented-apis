module
public import AuthzProof.ProjectionAnchors
public import AuthzProof.ProjectionContext
public import AuthzProof.FencingDelivery
public import AuthzProof.AuthorityBounds
public import AuthzProof.Alias

/-! §§3.8, 4.1. The whole answer to a context query: which refusal, or which
    stamp, contexts and key table, from any query, snapshot and alias table;
    then the same from the public server and pin entry points. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
set_option linter.deprecated.syntax false

namespace AuthzProof.ProjectionAnswer
open Triple ContextProjectionAnchors ProjectionAnchors ProjectionContext ProjectionGroups NameOrder Hierarchy PlanNames
open FreshnessComplete

section
variable (catalog : descriptor.Catalog) (rules : List policy.Rule) (boundaries : Slice policy.document.Boundary)
  (profile : context.Profile) (budget : Option Std.Usize)

/-- One context per pool, in the same order, over one key table with no unused set. -/
structure Listed (pools : List Pool) (contexts : List context.Context) (sets : List context.KeySet) : Prop where
  each : List.Forall₂ (fun g c => Described catalog rules boundaries g.1 profile budget sets c ∧
    c.requested_anchors = g.2) pools contexts
  table : Table sets
  used : ∀ s ∈ sets, ∃ c ∈ contexts, ∃ g ∈ c.claims.val, g.key_set = s.id
end

theorem Listed.nil {catalog rules boundaries profile budget} : Listed catalog rules boundaries profile budget [] [] [] :=
  ⟨.nil, .nil, by simp⟩

theorem listed (catalog : descriptor.Catalog) (rules : Slice policy.Rule) (boundaries : Slice policy.document.Boundary)
    (profile : context.Profile) (budget : Option Std.Usize) (pools : List Pool)
    (distinct : (catalog.keys.val.map (·.permission.key)).Nodup) (names : ∀ g ∈ pools, Canonical g.1)
    (canon : ∀ r ∈ rules.val, Canonical r.scope) (room : 512 * rules.val.length + 70000 < UScalarTy.Usize.size)
    (wide : pools.length * (catalog.keys.val.length * (rules.val.length + 1)) + 2 < UScalarTy.Usize.size)
    (few : pools.length + 1 < UScalarTy.Usize.size) :
    ∃ r, context.project_loop1 ⟨pools⟩ catalog rules boundaries profile budget (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) = .ok r ∧
      Listed catalog rules.val boundaries profile budget pools r.1.val r.2.val := by
  let K := catalog.keys.val.length * (rules.val.length + 1)
  have walk : ⦃⌜True⌝⦄ context.project_loop1 ⟨pools⟩ catalog rules boundaries profile budget (alloc.vec.Vec.new _) (alloc.vec.Vec.new _)
      ⦃⇓ r => ⌜Listed catalog rules.val boundaries profile budget pools r.1.val r.2.val⌝⦄ := by
    refine loop_total (σ := core.slice.iter.Iter Pool × alloc.vec.Vec context.Context × alloc.vec.Vec context.KeySet)
      (fun s => ∃ pre, pools = pre ++ s.1.remaining ∧ s.2.2.val.length ≤ pre.length * K ∧
        Listed catalog rules.val boundaries profile budget pre s.2.1.val s.2.2.val)
      (fun s => s.1.remaining.length)
      (fun r : alloc.vec.Vec context.Context × alloc.vec.Vec context.KeySet =>
        Listed catalog rules.val boundaries profile budget pools r.1.val r.2.val) ?_ _
      ⟨[], rfl, by simp, .nil⟩ (by simp [LoopBound.steps])
    rintro ⟨⟨rest⟩, cs, sets⟩ ⟨pre, split, size, inv⟩
    dsimp only at split size inv
    refine total_iff.mpr fun _ => ?_
    unfold context.project_loop1.body
    cases rest with
    | nil =>
      simp only [core.slice.iter.IteratorSliceIter.next_nil, bind_ok]
      refine ⟨_, rfl, ?_⟩
      rw [List.append_nil] at split
      subst split; exact inv
    | cons g rest =>
      obtain ⟨anchor, requested⟩ := g
      have mg : (anchor, requested) ∈ pools := by rw [split]; simp
      have len := congrArg List.length split
      simp only [List.length_append, List.length_cons] at len
      have wide' : (pre.length + 1) * K + 2 < UScalarTy.Usize.size := by
        have : (pre.length + 1) * K ≤ pools.length * K := Nat.mul_le_mul_right K (by omega)
        show _ < _
        have w : pools.length * K + 2 < UScalarTy.Usize.size := wide
        omega
      rw [Nat.add_mul, Nat.one_mul] at wide'
      obtain ⟨c, out, run, told, asked, table, keep, grew, use⟩ := project_context_exact catalog rules boundaries anchor
        requested profile budget sets distinct (names _ mg) canon inv.table room (by show _ + K + 2 < _; omega)
      have grew : out.val.length ≤ sets.val.length + K := grew
      have count := inv.each.length_eq
      obtain ⟨cs', rc, ec⟩ := total (push_spec cs c) (by omega)
      simp only [core.slice.iter.IteratorSliceIter.next_cons, alloc.vec.Vec.deref_eq, run, rc, bind_ok]
      refine ⟨_, rfl, ⟨pre ++ [(anchor, requested)], by simp [split], ?_, ?_, table, fun s m => ?_⟩, by simp⟩
      · show out.val.length ≤ _
        rw [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]; omega
      · show List.Forall₂ _ _ cs'.val
        rw [ec]
        exact List.rel_append (inv.each.imp fun g c h => ⟨h.1.grow fun s m => keep.subset m, h.2⟩) (.cons ⟨told, asked⟩ .nil)
      · show ∃ c ∈ cs'.val, _
        rw [ec]
        rcases use s m with m | ⟨g, m, e⟩
        · obtain ⟨c, mc, h⟩ := inv.used s m
          exact ⟨c, List.mem_append_left _ mc, h⟩
        · exact ⟨c, List.mem_append_right _ List.mem_cons_self, g, m, e⟩
  exact total walk trivial

private theorem direct (catalog : descriptor.Catalog) (rules : Slice policy.Rule) (boundaries : Slice policy.document.Boundary)
    (profile : context.Profile) (it cs sets) :
    context.project_loop0 it catalog rules boundaries profile cs sets =
      context.project_loop1 it catalog rules boundaries profile none cs sets := rfl

/-! ## The answer -/

/-- §4.1's admission of a query, before its aliases or snapshot are read. -/
def Asked (catalog : descriptor.Catalog) (q : context.Query) (aliases : Slice alias.Alias) : Prop :=
  catalog.service = some q.service ∧ q.anchors.val ≠ [] ∧ q.anchors.val.length ≤ 1024 ∧
    ValidAnchors catalog aliases q.anchors.val

/-- Whether this store projects at all, and with what per-key descendant budget. -/
def Budget : context.Projection → Option (Option Std.Usize)
  | .Declarations => none
  | .Direct => some none
  | .Indexed _ budget => some budget

def Negotiated (mode : context.Projection) (asked : context.Profile) : context.Profile :=
  match mode with
  | .Indexed .ScopedClaims _ => asked
  | _ => .GrantShaped

/-- A usable query over a serving store: one context per pool, or the alias fault. -/
def Replied (catalog : descriptor.Catalog) (rules : List policy.Rule) (q : context.Query) (aliases : Slice alias.Alias)
    (boundaries : Slice policy.document.Boundary) (stamp : context.Stamp) (profile : context.Profile)
    (budget : Option Std.Usize) : Checked context.Response → Prop
  | .Err e => Resolves catalog aliases q.anchors.val (.Err e)
  | .Ok r => ∃ pools, Resolves catalog aliases q.anchors.val (.Ok pools) ∧ r.stamp = stamp ∧ r.profile = profile ∧
      r.discarded.val = 0 ∧ Listed catalog rules boundaries profile budget pools.val r.contexts.val r.key_sets.val

/-- The refusals in the order they are decided, then the answer. -/
def Answers (catalog : descriptor.Catalog) (rules : List policy.Rule) (q : context.Query) (snapshot : context.Snapshot)
    (etag subject : Str) (aliases : Slice alias.Alias) (mode : context.Projection)
    (boundaries : Slice policy.document.Boundary) (out : Checked context.Response) : Prop :=
  (¬ Asked catalog q aliases ∧ out = .Err .InvalidQuery) ∨
  Asked catalog q aliases ∧ (
    (¬ Alias.ValidForCatalog catalog aliases.val ∧ out = .Err .Fault) ∨
    Alias.ValidForCatalog catalog aliases.val ∧ (
      (∃ e, WireToken snapshot q (.Err e) ∧ out = .Err e) ∨
      ∃ token expires, WireToken snapshot q (.Ok token) ∧ Minimum snapshot.proof_expiry snapshot.session_expiry expires ∧
        match Budget mode with
        | none => out = .Err .Disabled
        | some budget => Replied catalog rules q aliases boundaries ⟨q.service, etag, subject, token, expires⟩
            (Negotiated mode q.maximum) budget out))

theorem project_exact (catalog : descriptor.Catalog) (rules : Slice policy.Rule) (q : context.Query)
    (snapshot : context.Snapshot) (etag subject : Str) (aliases : Slice alias.Alias) (mode : context.Projection)
    (boundaries : Slice policy.document.Boundary) (distinct : (catalog.keys.val.map (·.permission.key)).Nodup)
    (anchors : ∀ n ∈ q.anchors.val, Canonical n) (targets : Targets (.Verified aliases))
    (floor : ∀ text, q.floor = some text → Utf8Valid text.bytes.val)
    (canon : ∀ r ∈ rules.val, Canonical r.scope) (room : 512 * rules.val.length + 70000 < UScalarTy.Usize.size)
    (wide : q.anchors.val.length * (catalog.keys.val.length * (rules.val.length + 1)) + 2 < UScalarTy.Usize.size) :
    ∃ r, context.project catalog rules q snapshot etag subject aliases mode boundaries = .ok r ∧
      Answers catalog rules.val q snapshot etag subject aliases mode boundaries r := by
  obtain ⟨admitted, rq, lq⟩ := validate_query_exact catalog q aliases anchors targets
  unfold context.project
  simp only [rq, bind_ok]
  cases admitted with
  | Err e =>
    obtain ⟨rfl, no⟩ := lq
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame]
    exact ⟨_, rfl, .inl ⟨no, rfl⟩⟩
  | Ok service =>
    obtain ⟨a, rfl, b, few, d⟩ := lq
    have asked : Asked catalog q aliases := ⟨a, b, few, d⟩
    obtain ⟨good, rg, lg⟩ := Alias.valid_for_catalog_iff catalog aliases
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, rg]
    cases good with
    | false => exact ⟨_, rfl, .inr ⟨asked, .inl ⟨fun h => (nomatch lg.mpr h), rfl⟩⟩⟩
    | true =>
      have good := lg.mp rfl
      obtain ⟨token, _, rt, rfl, lt⟩ := snapshot_token snapshot q floor
      simp only [ite_true, rt, bind_ok]
      cases token with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame, bind_ok]
        exact ⟨_, rfl, .inr ⟨asked, .inr ⟨good, .inl ⟨e, (lt _).mpr rfl, rfl⟩⟩⟩⟩
      | Ok token =>
        obtain ⟨expires, _, re, rfl, le⟩ := snapshot_expires snapshot
        have prof : context.Projection.profile mode q.maximum = .ok (Negotiated mode q.maximum) := by
          cases mode with
          | Declarations | Direct => rfl
          | Indexed m b => cases m <;> cases h : q.maximum <;> rfl
        have rest (out) (h : match Budget mode with
            | none => out = .Err .Disabled
            | some budget => Replied catalog rules.val q aliases boundaries ⟨q.service, etag, subject, token, expires⟩
                (Negotiated mode q.maximum) budget out) :
            Answers catalog rules.val q snapshot etag subject aliases mode boundaries out :=
          .inr ⟨asked, .inr ⟨good, .inr ⟨token, expires, (lt _).mpr rfl, (le _).mpr rfl, h⟩⟩⟩
        obtain ⟨pools, rp, lp⟩ := resolve_anchors_exact catalog q.anchors aliases anchors targets
          (by have : 1026 < UScalarTy.Usize.size := by decide
              omega)
        simp only [re, prof, bind_ok]
        have tail (budget : Option Std.Usize) : ∃ out, (do
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch pools
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue val2 =>
              let s1 := alloc.vec.Vec.deref val2
              let iter ← core.slice.Slice.iter s1
              let (contexts, key_sets) ← context.project_loop1 iter catalog rules boundaries (Negotiated mode q.maximum) budget
                (alloc.vec.Vec.new context.Context) (alloc.vec.Vec.new context.KeySet)
              let s2 ← alloc.string.String.clone etag
              let s3 ← alloc.string.String.clone subject
              Result.ok (core.result.Result.Ok (⟨⟨q.service, s2, s3, token, expires⟩, Negotiated mode q.maximum, key_sets, contexts,
                (⟨0, by decide⟩ : Std.Usize)⟩ : context.Response))
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual context.Response
                (core.convert.FromSame context.ContextError) residual) = Result.ok out ∧
            Replied catalog rules.val q aliases boundaries ⟨q.service, etag, subject, token, expires⟩
              (Negotiated mode q.maximum) budget out := by
          cases pools with
          | Err e =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame]
            exact ⟨_, rfl, lp⟩
          | Ok pools =>
            obtain ⟨_, _, count, own, _⟩ := id lp
            obtain ⟨⟨cs, sets⟩, rl, ll⟩ := listed catalog rules boundaries (Negotiated mode q.maximum) budget pools.val distinct
              (fun g m => (own g m).1) canon room
              (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right _ count) 2) wide)
              (by have : 1026 < UScalarTy.Usize.size := by decide
                  omega)
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, alloc.vec.Vec.deref_eq, core.slice.Slice.iter, rl, textClone]
            exact ⟨_, rfl, _, lp, rfl, rfl, rfl, ll⟩
        cases mode with
        | Declarations => exact ⟨_, rfl, rest _ rfl⟩
        | Direct =>
          obtain ⟨out, run, law⟩ := tail none
          simp only [alloc.vec.Vec.deref_eq, rp, bind_ok, direct] at run ⊢
          exact ⟨out, run, rest out law⟩
        | Indexed m budget =>
          obtain ⟨out, run, law⟩ := tail budget
          simp only [alloc.vec.Vec.deref_eq, rp, bind_ok] at run ⊢
          exact ⟨out, run, rest out law⟩

#print axioms project_exact
end AuthzProof.ProjectionAnswer
