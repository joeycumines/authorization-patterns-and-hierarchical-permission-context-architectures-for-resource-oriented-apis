module
public import AuthzProof.ProjectionAnchors
public import AuthzProof.ProjectionContext
public import AuthzProof.ContextReuse
public import AuthzProof.FencingDelivery
public import AuthzProof.AuthorityBounds
public import AuthzProof.Alias

/-! §§3.8, 4.1. The whole answer to a context query: which refusal, or which
    stamp, contexts and key table, from any query, snapshot and alias table;
    then the same from the public server and pin entry points. A stored proof
    that states the truth changes nothing but how long the answer lives. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
set_option linter.deprecated.syntax false

namespace AuthzProof.ProjectionAnswer
open Triple ContextProjectionAnchors ProjectionAnchors ProjectionContext ProjectionGroups NameOrder Hierarchy PlanNames
open FreshnessComplete ContextReuse Freshness

section
variable (catalog : descriptor.Catalog) (rules : List policy.Rule) (boundaries : Slice policy.document.Boundary)
  (profile : context.Profile) (budget : Option Std.Usize)

/-- One context per pool, in the same order, over one key table with no unused set. -/
structure Listed (pools : List Pool) (contexts : List context.Context) (sets : List context.KeySet) : Prop where
  each : List.Forall₂ (fun g c => Described catalog rules boundaries g.1 profile budget sets c ∧
    c.requested_anchors = g.2) pools contexts
  table : Table sets
  used : ∀ s ∈ sets, ∃ c ∈ contexts, ∃ g ∈ c.claims.val, g.key_set = s.id
  few : ∀ c ∈ contexts, c.claims.val.length ≤ catalog.keys.val.length * (rules.length + 1)
end

theorem Listed.nil {catalog rules boundaries profile budget} : Listed catalog rules boundaries profile budget [] [] [] :=
  ⟨.nil, .nil, by simp, by simp⟩

/-- A stored proof states what a projection of its anchor would, in its own key table. -/
structure Truthful (catalog : descriptor.Catalog) (rules : List policy.Rule) (boundaries : Slice policy.document.Boundary)
    (profile : context.Profile) (budget : Option Std.Usize) (p : server.cache.SharedProof) : Prop where
  name : Canonical p.anchor
  tells : Described catalog rules boundaries p.anchor profile budget p.key_sets.val ⟨p.anchor, alloc.vec.Vec.new _, p.claims, false⟩
  table : Table p.key_sets.val
  short : p.key_sets.val.length < 2 ^ 31
  few : p.claims.val.length ≤ catalog.keys.val.length * (rules.length + 1)

theorem listed (catalog : descriptor.Catalog) (rules : Slice policy.Rule) (boundaries : Slice policy.document.Boundary)
    (basis : Str) (proofs : Slice server.cache.SharedProof) (now own : freshness.Timestamp)
    (profile : context.Profile) (budget : Option Std.Usize) (pools : List Pool)
    (distinct : (catalog.keys.val.map (·.permission.key)).Nodup) (names : ∀ g ∈ pools, Canonical g.1)
    (canon : ∀ r ∈ rules.val, Canonical r.scope) (room : 512 * rules.val.length + 70000 < UScalarTy.Usize.size)
    (wide : pools.length * (catalog.keys.val.length * (rules.val.length + 1)) + 2 < UScalarTy.Usize.size)
    (few : pools.length + 1 < UScalarTy.Usize.size)
    (truthful : basis.bytes.val ≠ [] → ∀ p ∈ proofs.val, p.basis = basis → Truthful catalog rules.val boundaries profile budget p) :
    ∃ r, context.project_loop1 ⟨pools⟩ catalog rules boundaries basis proofs now own profile budget (alloc.vec.Vec.new _)
        (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) = .ok r ∧
      Listed catalog rules.val boundaries profile budget pools r.2.1.val r.2.2.1.val ∧
      Shortened basis proofs.val now (pools.map (·.1)) own r.1 ∧ Computed basis proofs.val now (pools.map (·.1)) r.2.2.2.val := by
  let K := catalog.keys.val.length * (rules.val.length + 1)
  let Good (pre : List Pool) (r : freshness.Timestamp × alloc.vec.Vec context.Context × alloc.vec.Vec context.KeySet × alloc.vec.Vec Std.Usize) : Prop :=
    Listed catalog rules.val boundaries profile budget pre r.2.1.val r.2.2.1.val ∧
      Shortened basis proofs.val now (pre.map (·.1)) own r.1 ∧ Computed basis proofs.val now (pre.map (·.1)) r.2.2.2.val
  have walk : ⦃⌜True⌝⦄ context.project_loop1 ⟨pools⟩ catalog rules boundaries basis proofs now own profile budget (alloc.vec.Vec.new _)
      (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) ⦃⇓ r => ⌜Good pools r⌝⦄ := by
    refine loop_total (σ := core.slice.iter.Iter Pool × freshness.Timestamp × alloc.vec.Vec context.Context × alloc.vec.Vec context.KeySet ×
        alloc.vec.Vec Std.Usize)
      (fun s => ∃ pre, pools = pre ++ s.1.remaining ∧ s.2.2.2.1.val.length ≤ pre.length * K ∧ s.2.2.2.2.val.length ≤ pre.length ∧ Good pre s.2)
      (fun s => s.1.remaining.length) (Good pools) ?_ _
      ⟨[], rfl, by simp, Nat.le_refl _, .nil, .nil, .nil⟩ (by simp [LoopBound.steps])
    rintro ⟨⟨rest⟩, last, cs, sets, places⟩ ⟨pre, split, size, held, inv, lives, placed⟩
    dsimp only at split size held inv lives placed
    refine total_iff.mpr fun _ => ?_
    unfold context.project_loop1.body
    cases rest with
    | nil =>
      simp only [core.slice.iter.IteratorSliceIter.next_nil, bind_ok]
      refine ⟨_, rfl, ?_⟩
      rw [List.append_nil] at split
      subst split; exact ⟨inv, lives, placed⟩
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
      have count := inv.each.length_eq
      have spent {n : Nat} (h : n ≤ sets.val.length + K) : n ≤ (pre ++ [(anchor, requested)]).length * K := by
        rw [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]; omega
      have grown {c : context.Context} {out : alloc.vec.Vec context.KeySet} (keep : sets.val <+: out.val) (table : Table out.val)
          (told : Described catalog rules.val boundaries anchor profile budget out.val c) (asked : c.requested_anchors = requested)
          (use : ∀ s ∈ out.val, s ∈ sets.val ∨ ∃ g ∈ c.claims.val, g.key_set = s.id) (small : c.claims.val.length ≤ K) :
          Listed catalog rules.val boundaries profile budget (pre ++ [(anchor, requested)]) (cs.val ++ [c]) out.val :=
        ⟨List.rel_append (inv.each.imp fun g c h => ⟨h.1.grow fun s m => keep.subset m, h.2⟩) (.cons ⟨told, asked⟩ .nil), table, fun s m => by
          rcases use s m with m | ⟨g, m, e⟩
          · obtain ⟨c, mc, h⟩ := inv.used s m
            exact ⟨c, List.mem_append_left _ mc, h⟩
          · exact ⟨c, List.mem_append_right _ List.mem_cons_self, g, m, e⟩,
          fun x m => (List.mem_append.mp m).elim (inv.few x) fun m => List.mem_singleton.mp m ▸ small⟩
      obtain ⟨o, look, place⟩ := stands_exact proofs basis anchor now
      cases o with
      | none =>
        obtain ⟨c, out, run, told, asked, table, keep, grew, use, small⟩ := project_context_exact catalog rules boundaries anchor
          requested profile budget sets distinct (names _ mg) canon inv.table room (by show _ + K + 2 < _; omega)
        obtain ⟨cs', rc, ec⟩ := total (push_spec cs c) (by omega)
        obtain ⟨places', rp, ep⟩ := total (push_spec places cs.len) (by omega)
        simp only [core.slice.iter.IteratorSliceIter.next_cons, look, alloc.vec.Vec.deref_eq, rp, run, rc, bind_ok]
        refine ⟨_, rfl, ⟨pre ++ [(anchor, requested)], by simp [split], spent grew, ?_, ?_, ?_, ?_⟩, by simp⟩
        · show places'.val.length ≤ _
          rw [ep]; simp only [List.length_append, List.length_singleton]; omega
        · show Listed _ _ _ _ _ _ cs'.val out.val
          rw [ec]; exact grown keep table told asked use small
        · show Shortened _ _ _ ((pre ++ [(anchor, requested)]).map (·.1)) _ _
          rw [List.map_append]; exact lives.fresh place
        · show Computed _ _ _ ((pre ++ [(anchor, requested)]).map (·.1)) places'.val
          rw [List.map_append, ep]
          exact placed.fresh place (by rw [alloc.vec.Vec.len_val, List.length_map, count])
      | some i =>
        obtain ⟨p, known, stands⟩ := place
        have true_ := truthful (stands_basis stands) p stands.mem stands.1.2.1
        have same : p.anchor = anchor := name_inj true_.name (names _ mg) (congrArg (·.bytes.val) stands.1.2.2.1)
        have few : p.claims.val.length ≤ K := true_.few
        obtain ⟨claims, out, run, each, table, keep, grew, use⟩ := renumber_exact p.claims p.key_sets sets inv.table true_.table.sorted
          (fun g m => by obtain ⟨s, ms, e, _⟩ := true_.tells.keys g m; exact ⟨s, ms, e⟩) (by omega)
        obtain ⟨last', rl, _⟩ := earlier_total last p.expires
        obtain ⟨cs', rc, ec⟩ := total (push_spec cs ⟨anchor, requested, claims, false⟩) (by omega)
        have copy : alloc.slice.Slice.to_vec name.Name.Insts.CoreCloneClone requested = .ok requested :=
          alloc.vec.CloneVec.clone_eq_self_iff.mpr fun n _ => nameClone n
        simp only [core.slice.iter.IteratorSliceIter.next_cons, look, known, server.cache.SharedProof.impl.expires,
          server.cache.SharedProof.impl.claims, server.cache.SharedProof.impl.key_sets, rl, nameClone, copy, alloc.vec.Vec.deref_eq, run, rc, bind_ok]
        refine ⟨_, rfl, ⟨pre ++ [(anchor, requested)], by simp [split], spent (n := out.val.length) (by omega), ?_, ?_, ?_, ?_⟩, by simp⟩
        · show places.val.length ≤ _
          rw [List.length_append, List.length_singleton]; omega
        · show Listed _ _ _ _ _ _ cs'.val out.val
          rw [ec]
          exact grown keep table (same ▸ renumbered true_.tells true_.table true_.short each requested) rfl
            (fun s m => (use s m).imp_right (·.1)) (by show claims.val.length ≤ K; rw [← each.length_eq]; exact few)
        · show Shortened _ _ _ ((pre ++ [(anchor, requested)]).map (·.1)) _ _
          rw [List.map_append]; exact lives.reuse stands rl
        · show Computed _ _ _ ((pre ++ [(anchor, requested)]).map (·.1)) _
          rw [List.map_append]; exact placed.reuse stands
  exact total walk trivial

private theorem direct (catalog : descriptor.Catalog) (rules : Slice policy.Rule) (boundaries : Slice policy.document.Boundary)
    (profile : context.Profile) (it basis proofs now own cs sets places) :
    context.project_loop0 it catalog rules boundaries basis proofs now own profile cs sets places =
      context.project_loop1 it catalog rules boundaries basis proofs now own profile none cs sets places := rfl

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

/-- **What stored proofs change.** A refusal is the one a fresh projection gives. An answer is one a fresh projection
    could give, except that it lives no longer than the proofs it uses, and it names the contexts it computed. -/
def Reused (catalog : descriptor.Catalog) (rules : List policy.Rule) (q : context.Query) (snapshot : context.Snapshot)
    (etag subject : Str) (aliases : Slice alias.Alias) (mode : context.Projection) (boundaries : Slice policy.document.Boundary)
    (basis : Str) (proofs : List server.cache.SharedProof) (now : freshness.Timestamp) :
    Checked (context.Response × alloc.vec.Vec Std.Usize) → Prop
  | .Err e => Answers catalog rules q snapshot etag subject aliases mode boundaries (.Err e)
  | .Ok (r, places) => ∃ own, Minimum snapshot.proof_expiry snapshot.session_expiry own ∧
      Answers catalog rules q snapshot etag subject aliases mode boundaries (.Ok {r with stamp := {r.stamp with expires := own}}) ∧
      Shortened basis proofs now (r.contexts.val.map (·.anchor)) own r.stamp.expires ∧
      Computed basis proofs now (r.contexts.val.map (·.anchor)) places.val

theorem Listed.anchors {catalog rules boundaries profile budget pools contexts sets}
    (l : Listed catalog rules boundaries profile budget pools contexts sets) : contexts.map (·.anchor) = pools.map (·.1) := by
  have each := l.each
  clear l
  induction each with
  | nil => rfl
  | cons h _ ih => simp only [List.map_cons, h.1.here, ih]

theorem reused_exact (catalog : descriptor.Catalog) (rules : Slice policy.Rule) (q : context.Query)
    (snapshot : context.Snapshot) (etag subject : Str) (aliases : Slice alias.Alias) (mode : context.Projection)
    (boundaries : Slice policy.document.Boundary) (basis : Str) (proofs : Slice server.cache.SharedProof) (now : freshness.Timestamp)
    (distinct : (catalog.keys.val.map (·.permission.key)).Nodup)
    (anchors : ∀ n ∈ q.anchors.val, Canonical n) (targets : Targets (.Verified aliases))
    (floor : ∀ text, q.floor = some text → Utf8Valid text.bytes.val)
    (canon : ∀ r ∈ rules.val, Canonical r.scope) (room : 512 * rules.val.length + 70000 < UScalarTy.Usize.size)
    (wide : q.anchors.val.length * (catalog.keys.val.length * (rules.val.length + 1)) + 2 < UScalarTy.Usize.size)
    (truthful : ∀ budget, Budget mode = some budget → basis.bytes.val ≠ [] → ∀ p ∈ proofs.val, p.basis = basis →
      Truthful catalog rules.val boundaries (Negotiated mode q.maximum) budget p) :
    ∃ r, context.project catalog rules q snapshot etag subject aliases mode boundaries basis proofs now = .ok r ∧
      Reused catalog rules.val q snapshot etag subject aliases mode boundaries basis proofs.val now r := by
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
        obtain ⟨own, _, re, rfl, le⟩ := snapshot_expires snapshot
        have prof : context.Projection.profile mode q.maximum = .ok (Negotiated mode q.maximum) := by
          cases mode with
          | Declarations | Direct => rfl
          | Indexed m b => cases m <;> cases h : q.maximum <;> rfl
        have rest (out) (h : match Budget mode with
            | none => out = .Err .Disabled
            | some budget => Replied catalog rules.val q aliases boundaries ⟨q.service, etag, subject, token, own⟩
                (Negotiated mode q.maximum) budget out) :
            Answers catalog rules.val q snapshot etag subject aliases mode boundaries out :=
          .inr ⟨asked, .inr ⟨good, .inr ⟨token, own, (lt _).mpr rfl, (le _).mpr rfl, h⟩⟩⟩
        obtain ⟨pools, rp, lp⟩ := resolve_anchors_exact catalog q.anchors aliases anchors targets
          (by have : 1026 < UScalarTy.Usize.size := by decide
              omega)
        simp only [re, prof, bind_ok]
        have tail (budget : Option Std.Usize) (chosen : Budget mode = some budget) : ∃ out, (do
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch pools
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue val2 =>
              let s1 := alloc.vec.Vec.deref val2
              let iter ← core.slice.Slice.iter s1
              let (expires1, contexts, key_sets, computed) ← context.project_loop1 iter catalog rules boundaries basis proofs now own
                (Negotiated mode q.maximum) budget (alloc.vec.Vec.new context.Context) (alloc.vec.Vec.new context.KeySet)
                (alloc.vec.Vec.new Std.Usize)
              let s2 ← alloc.string.String.clone etag
              let s3 ← alloc.string.String.clone subject
              Result.ok (core.result.Result.Ok ((⟨⟨q.service, s2, s3, token, expires1⟩, Negotiated mode q.maximum, key_sets, contexts,
                (⟨0, by decide⟩ : Std.Usize)⟩ : context.Response), computed))
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (context.Response × alloc.vec.Vec Std.Usize)
                (core.convert.FromSame context.ContextError) residual) = Result.ok out ∧
            Reused catalog rules.val q snapshot etag subject aliases mode boundaries basis proofs.val now out := by
          cases pools with
          | Err e =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame]
            exact ⟨_, rfl, rest _ (by rw [chosen]; exact lp)⟩
          | Ok pools =>
            obtain ⟨_, _, count, each, _⟩ := id lp
            obtain ⟨⟨last, cs, sets, places⟩, rl, ll, lives, placed⟩ := listed catalog rules boundaries basis proofs now own
              (Negotiated mode q.maximum) budget pools.val distinct (fun g m => (each g m).1) canon room
              (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right _ count) 2) wide)
              (by have : 1026 < UScalarTy.Usize.size := by decide
                  omega) (truthful budget chosen)
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, alloc.vec.Vec.deref_eq, core.slice.Slice.iter, rl, textClone]
            refine ⟨_, rfl, own, (le _).mpr rfl, rest _ ?_, by rw [ll.anchors]; exact lives, by rw [ll.anchors]; exact placed⟩
            rw [chosen]; exact ⟨_, lp, rfl, rfl, rfl, ll⟩
        cases mode with
        | Declarations => exact ⟨_, rfl, rest _ rfl⟩
        | Direct =>
          obtain ⟨out, run, law⟩ := tail none rfl
          simp only [alloc.vec.Vec.deref_eq, rp, bind_ok, direct] at run ⊢
          exact ⟨out, run, law⟩
        | Indexed m budget =>
          obtain ⟨out, run, law⟩ := tail budget rfl
          simp only [alloc.vec.Vec.deref_eq, rp, bind_ok] at run ⊢
          exact ⟨out, run, law⟩

/-- With nothing to reuse the answer is a fresh projection's, and all of it was computed. -/
theorem Reused.fresh {catalog rules q snapshot etag subject aliases mode boundaries basis proofs now r places}
    (h : Reused catalog rules q snapshot etag subject aliases mode boundaries basis proofs now (.Ok (r, places)))
    (none_ : ∀ a p, ¬ Stands basis proofs now a p) :
    Answers catalog rules q snapshot etag subject aliases mode boundaries (.Ok r) ∧
      places.val.map (·.val) = List.range r.contexts.val.length := by
  obtain ⟨own, _, law, lives, inOrder, placed⟩ := h
  have e : own = r.stamp.expires := (same_instant fun t => (lives t).trans
    ⟨(·.1), fun h => ⟨h, fun a _ p st => absurd st (none_ a p)⟩⟩).symm
  refine ⟨by rw [e] at law; exact law, ?_⟩
  refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ x y => absurd y (by omega)) (List.pairwise_map.mpr inOrder)
    List.pairwise_lt_range ((List.perm_ext_iff_of_nodup ?_ List.nodup_range).mpr fun i => ?_)
  · exact (List.pairwise_map.mpr inOrder).imp fun h => Nat.ne_of_lt h
  · rw [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨j, m, rfl⟩
      obtain ⟨a, here, _⟩ := (placed j).mp m
      simpa using (List.getElem?_eq_some_iff.mp here).1
    · intro l
      have big : i < UScalarTy.Usize.size := Nat.lt_trans l r.contexts.bound
      exact ⟨⟨i, big⟩, (placed _).mpr ⟨_, List.getElem?_eq_getElem (by simpa using l), none_ _⟩, rfl⟩

#print axioms reused_exact
end AuthzProof.ProjectionAnswer
