module
public import AuthzProof.ProjectionAnswer

/-! §3.6. A key's rules cannot be seen from an anchor strictly above its privacy boundary: two sets of rules that
    say the same of every other key give the same context there, claim for claim and in the same order. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
set_option linter.deprecated.syntax false

namespace AuthzProof.PrivateUnseen
open Triple ContextLaws ContextProjectionGeometry NameOrder Hierarchy ProjectionCells ProjectionClaims ProjectionGroups
  ProjectionContext Grants ProjectionAnswer ProjectionAnchors ContextProjectionAnchors PlanNames FreshnessComplete

/-- The anchor is strictly above the key's privacy boundary: a declared level is deeper than the anchor and may lie
    beneath it. -/
def Overhead (boundaries : Slice policy.document.Boundary) (key : Str) (anchor : name.Name) : Prop :=
  ∃ b ∈ boundaries.val, b.key = key ∧ anchor.segments.val.length < b.level.atoms.val.length ∧
    ∀ i < anchor.segments.val.length, Grants.Agrees b.level anchor i

/-- Every statement `a` makes of the key is made by `b`: the same effect at the same scope, as certain. Which other keys
    a rule carries, whether it is marked private and which grant it came from do not matter. -/
def Repeats (key : Str) (a b : List policy.Rule) : Prop :=
  ∀ r ∈ a, key ∈ r.keys.val → ∃ q ∈ b, key ∈ q.keys.val ∧ q.scope = r.scope ∧ q.effect = r.effect ∧
    q.predicate = r.predicate ∧ q.may_error = r.may_error ∧ q.final_rule = r.final_rule

/-- Both sets of rules say the same of the key. -/
def Agree (key : Str) (a b : List policy.Rule) : Prop := Repeats key a b ∧ Repeats key b a

theorem Agree.symm {key a b} (h : Agree key a b) : Agree key b a := ⟨h.2, h.1⟩

/-- Every private rule is certain and has a declared boundary at or beneath its scope. A policy write demands this, and
    the operator is alerted of a supplied grant that lacks it. -/
def Bounded (boundaries : Slice policy.document.Boundary) (rules : List policy.Rule) : Prop :=
  ∀ r ∈ rules, r.hidden = true → ∀ key ∈ r.keys.val, Sure r ∧ ∃ b ∈ boundaries.val, b.key = key ∧ Reaches b.level r.scope

/-! ## The anchor's side of the boundary -/

theorem overhead_iff {boundaries key anchor} {region : domain.Pattern}
    (here : region.atoms.val = anchor.segments.val.map .Literal) :
    PrivateBelow boundaries key region ↔ Overhead boundaries key anchor := by
  have whole (xs : List Str) : (xs.map domain.Atom.Literal).takeWhile LiteralAtom = xs.map .Literal := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.takeWhile_cons, LiteralAtom, ih, ite_true]
  have len : FixedLength region = anchor.segments.val.length := by rw [FixedLength, here, whole, List.length_map]
  have at_ (i : Nat) (t : Str) : region.atoms.val[i]? = some (.Literal t) ↔ anchor.segments.val[i]? = some t := by
    rw [here, List.getElem?_map]; cases anchor.segments.val[i]? <;> simp
  unfold PrivateBelow Overhead
  refine exists_congr fun b => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [len]
  refine and_congr_right fun deep => ?_
  have deep : anchor.segments.val.length < b.level.atoms.val.length := deep
  have size : region.atoms.val.length = anchor.segments.val.length := by rw [here, List.length_map]
  constructor
  · intro h i lt t e
    obtain ⟨s, hs⟩ : ∃ s, anchor.segments.val[i]? = some s := ⟨_, List.getElem?_eq_getElem lt⟩
    rw [hs, h i (by omega) t s e ((at_ i s).mpr hs)]
  · intro h i lt x y hx hy
    have := h i (by omega) x hx
    rw [(at_ i y).mp hy] at this
    exact (Option.some.inj this).symm

theorem risk_overhead {boundaries rules key anchor r} (safe : Bounded boundaries rules) (m : r ∈ rules)
    (risk : HiddenRisk key anchor r) : Overhead boundaries key anchor := by
  obtain ⟨hidden, carries, where_⟩ := risk
  obtain ⟨sure, b, mb, e, reach⟩ := safe r m hidden key carries
  rcases where_ with ⟨_, no⟩ | ⟨out, under⟩
  · exact absurd sure no
  have under : anchor.segments.val <+: r.scope.segments.val := under
  have lt : anchor.segments.val.length < r.scope.segments.val.length := by
    refine Nat.lt_of_le_of_ne under.length_le fun e => out ?_
    show r.scope.segments.val <+: anchor.segments.val
    rw [under.eq_of_length e]
  obtain ⟨deep, fits⟩ := reach.2.2.1
  refine ⟨b, mb, e, by omega, fun i li t ht => ?_⟩
  obtain ⟨hp, ht⟩ := List.getElem?_eq_some_iff.mp ht
  rw [fits i (by omega) hp t ht, List.getElem?_eq_getElem li, ← List.prefix_iff_getElem?.mp under i li]
  exact List.getElem?_eq_getElem _

/-- **A budget counts disclosable rules only.** Where a key is described, no rule the count sees is private. -/
theorem budget_disclosable {rules boundaries anchor} {k : descriptor.Key} (shown : Exposed rules boundaries anchor k)
    {r : policy.Rule} (m : r ∈ rules) (carries : k.permission.key ∈ r.keys.val) (below : Cuts rules k.permission.key anchor r.scope) :
    r.hidden = false := Bool.eq_false_iff.mpr fun hidden =>
  shown.2.2 ⟨r, m, hidden, carries, .inr ⟨fun back => absurd back.length_le (Nat.not_le.mpr below.1.2), below.1.1⟩⟩

/-! ## Claims depend only on what the rules say of the key -/

section
variable {key : Str} {a b : List policy.Rule} (same : Agree key a b)
include same

theorem Agree.cuts : Cuts a key = Cuts b key := by
  have one {x y} (h : Repeats key x y) {anchor n} : Cuts x key anchor n → Cuts y key anchor n := by
    rintro ⟨st, r, m, k, e⟩
    obtain ⟨q, mq, kq, eq, _⟩ := h r m k
    exact ⟨st, q, mq, kq, eq.trans e⟩
  funext anchor n
  exact propext ⟨one same.1, one same.2⟩

theorem Agree.starts : Starts a key = Starts b key := by
  funext anchor n; simp only [Starts, same.cuts]

theorem Agree.verdict : CellVerdict a key = CellVerdict b key := by
  have has {P : policy.Rule → Prop} (keep : ∀ r q : policy.Rule, q.effect = r.effect → q.predicate = r.predicate →
      q.may_error = r.may_error → q.final_rule = r.final_rule → P r → P q) (s) : Has a key s P ↔ Has b key s P := by
    have one {x y} (h : Repeats key x y) : Has x key s P → Has y key s P := by
      rintro ⟨r, m, ⟨c, k⟩, p⟩
      obtain ⟨q, mq, kq, eq, e1, e2, e3, e4⟩ := h r m k
      exact ⟨q, mq, ⟨eq ▸ c, kq⟩, keep r q e1 e2 e3 e4 p⟩
    exact ⟨one same.1, one same.2⟩
  have permit := has (P := CandidatePermit) fun r q e _ _ _ h => e.trans h
  have forbid := has (P := CandidateForbid) fun r q e _ _ _ h => e.trans h
  have sure := has (P := SurePermit) fun r q e p m _ h => ⟨e.trans h.1, p.trans h.2.1, m.trans h.2.2⟩
  have final := has (P := FinalForbid) fun r q e p m f h => ⟨e.trans h.1, ⟨p.trans h.2.1.1, m.trans h.2.1.2⟩, f.trans h.2.2⟩
  funext s k
  cases k <;> simp only [CellVerdict, permit, forbid, sure, final]

theorem Agree.claimed : Claimed a key = Claimed b key := by
  have turn : Turn a key = Turn b key := by
    funext anchor s h; simp only [Turn, Same, same.starts, same.verdict]
  funext anchor catalog entry profile c
  simp only [Claimed, Encloses, Uniform, Same, turn, same.starts, same.verdict]

theorem Agree.overBudget : OverBudget a key = OverBudget b key := by
  funext anchor budget; simp only [OverBudget, same.cuts]
end

/-- What the server projects for one key, in full. -/
theorem project_key_same (catalog : descriptor.Catalog) {a b : Slice policy.Rule} {entry : descriptor.Key}
    (same : Agree entry.permission.key a.val b.val) (anchor : name.Name) (profile : context.Profile) (budget : Option Std.Usize)
    (found : descriptor.Catalog.key catalog entry.permission.key = .ok (some entry)) (ca : Canonical anchor)
    (canonA : ∀ r ∈ a.val, Canonical r.scope) (canonB : ∀ r ∈ b.val, Canonical r.scope)
    (roomA : 512 * a.val.length + 70000 < UScalarTy.Usize.size) (roomB : 512 * b.val.length + 70000 < UScalarTy.Usize.size) :
    context.project_key catalog a entry.permission.key anchor profile budget =
      context.project_key catalog b entry.permission.key anchor profile budget := by
  obtain ⟨x, w, runA, overA, _, sortA, memA⟩ := project_key_exact catalog a _ anchor profile budget entry found ca canonA roomA
  obtain ⟨y, v, runB, overB, _, sortB, memB⟩ := project_key_exact catalog b _ anchor profile budget entry found ca canonB roomB
  obtain rfl : w = v := Bool.eq_iff_iff.mpr (overA.trans (by rw [same.overBudget]; exact overB.symm))
  have : x = y := Slice.val_inj (sorted_unique sortA sortB fun c => by rw [memA, memB, same.claimed])
  rw [runA, runB, this]

/-! ## One context -/

section
variable {catalog : descriptor.Catalog} {a b : Slice policy.Rule} {boundaries : Slice policy.document.Boundary}
  {anchor : name.Name}

/-- From this anchor, the rules differ only for keys whose privacy boundary lies beneath it. -/
def Unaffected (catalog : descriptor.Catalog) (boundaries : Slice policy.document.Boundary) (a b : List policy.Rule)
    (anchor : name.Name) : Prop :=
  ∀ k ∈ catalog.keys.val, Overhead boundaries k.permission.key anchor ∨ Agree k.permission.key a b

theorem moves {rules : Slice policy.Rule} {profile budget region k rest fs ks omitted x}
    (h : context.project_context_loop0.body catalog rules boundaries anchor profile budget region ⟨k :: rest⟩ fs ks omitted =
      .ok (.cont x)) : x.1 = ⟨rest⟩ := by
  unfold context.project_context_loop0.body at h
  simp only [core.slice.iter.IteratorSliceIter.next_cons, bind_ok] at h
  obtain ⟨r, _, h⟩ := ShapeBound.bind_ok_iff.mp h
  cases r
  · cases h; rfl
  obtain ⟨p, _, h⟩ := ShapeBound.bind_ok_iff.mp h
  cases p
  case true => cases h; rfl
  obtain ⟨q, _, h⟩ := ShapeBound.bind_ok_iff.mp h
  cases q
  case true => cases h; rfl
  obtain ⟨⟨_, _⟩, _, h⟩ := ShapeBound.bind_ok_iff.mp h
  cases omitted <;> simp only [Bool.false_eq_true, ite_true, ite_false] at h <;>
    obtain ⟨_, _, h⟩ := ShapeBound.bind_ok_iff.mp h <;> obtain ⟨⟨_, _⟩, _, h⟩ := ShapeBound.bind_ok_iff.mp h <;>
    cases h <;> rfl

theorem key_same (distinct : (catalog.keys.val.map (·.permission.key)).Nodup) (ca : Canonical anchor)
    (canonA : ∀ r ∈ a.val, Canonical r.scope) (canonB : ∀ r ∈ b.val, Canonical r.scope)
    (roomA : 512 * a.val.length + 70000 < UScalarTy.Usize.size) (roomB : 512 * b.val.length + 70000 < UScalarTy.Usize.size)
    (safeA : Bounded boundaries a.val) (safeB : Bounded boundaries b.val) {region : domain.Pattern}
    (here : region.atoms.val = anchor.segments.val.map .Literal) (profile budget) {k : descriptor.Key}
    (m : k ∈ catalog.keys.val) (apart : Overhead boundaries k.permission.key anchor ∨ Agree k.permission.key a.val b.val)
    (rest fs ks omitted) :
    context.project_context_loop0.body catalog a boundaries anchor profile budget region ⟨k :: rest⟩ fs ks omitted =
      context.project_context_loop0.body catalog b boundaries anchor profile budget region ⟨k :: rest⟩ fs ks omitted := by
  have both (why : (¬ ∃ p ∈ k.patterns.val, Reaches p anchor) ∨ PrivateBelow boundaries k.permission.key region) :
      context.project_context_loop0.body catalog a boundaries anchor profile budget region ⟨k :: rest⟩ fs ks omitted =
        context.project_context_loop0.body catalog b boundaries anchor profile budget region ⟨k :: rest⟩ fs ks omitted := by
    rw [context_key_withheld (why := why.imp_right .inl), context_key_withheld (why := why.imp_right .inl)]
  by_cases reach : ∃ p ∈ k.patterns.val, Reaches p anchor
  case neg => exact both (.inl reach)
  by_cases over : PrivateBelow boundaries k.permission.key region
  · exact both (.inr over)
  have low := mt (overhead_iff here).mpr over
  have same := apart.resolve_left low
  obtain ⟨p, rp, lp⟩ := private_rule_exact a k.permission.key anchor
  obtain ⟨q, rq, lq⟩ := private_rule_exact b k.permission.key anchor
  obtain rfl : p = false := Bool.eq_false_iff.mpr fun h => by
    obtain ⟨r, mr, risk⟩ := lp.mp h; exact low (risk_overhead safeA mr risk)
  obtain rfl : q = false := Bool.eq_false_iff.mpr fun h => by
    obtain ⟨r, mr, risk⟩ := lq.mp h; exact low (risk_overhead safeB mr risk)
  unfold context.project_context_loop0.body
  simp only [core.slice.iter.IteratorSliceIter.next_cons, bind_ok, rp, rq,
    project_key_same catalog same anchor profile budget (key_found distinct m) ca canonA canonB roomA roomB]

theorem sweep_same (distinct : (catalog.keys.val.map (·.permission.key)).Nodup) (ca : Canonical anchor)
    (canonA : ∀ r ∈ a.val, Canonical r.scope) (canonB : ∀ r ∈ b.val, Canonical r.scope)
    (roomA : 512 * a.val.length + 70000 < UScalarTy.Usize.size) (roomB : 512 * b.val.length + 70000 < UScalarTy.Usize.size)
    (safeA : Bounded boundaries a.val) (safeB : Bounded boundaries b.val) {region : domain.Pattern}
    (here : region.atoms.val = anchor.segments.val.map .Literal) (profile budget)
    (apart : Unaffected catalog boundaries a.val b.val anchor) (fs ks omitted) :
    context.project_context_loop0 ⟨catalog.keys.val⟩ catalog a boundaries anchor profile budget fs ks omitted region =
      context.project_context_loop0 ⟨catalog.keys.val⟩ catalog b boundaries anchor profile budget fs ks omitted region := by
  suffices aux : ∀ (rest : List descriptor.Key), rest ⊆ catalog.keys.val → ∀ fs ks omitted,
      iterate (fun (iter1, forms1, form_keys1, omitted1) => context.project_context_loop0.body catalog a boundaries anchor
          profile budget region iter1 forms1 form_keys1 omitted1) (rest.length + 1) (⟨rest⟩, fs, ks, omitted) =
        iterate (fun (iter1, forms1, form_keys1, omitted1) => context.project_context_loop0.body catalog b boundaries anchor
          profile budget region iter1 forms1 form_keys1 omitted1) (rest.length + 1) (⟨rest⟩, fs, ks, omitted) from
    by
      unfold context.project_context_loop0 loop
      exact aux catalog.keys.val (fun _ m => m) fs ks omitted
  intro rest
  induction rest with
  | nil =>
    intro _ fs ks omitted
    unfold context.project_context_loop0.body
    simp only [iterate, core.slice.iter.IteratorSliceIter.next_nil, bind_ok]
  | cons k rest ih =>
    intro sub fs ks omitted
    have mk := sub List.mem_cons_self
    rw [List.length_cons, iterate, iterate]
    dsimp only
    rw [← key_same distinct ca canonA canonB roomA roomB safeA safeB here profile budget mk (apart k mk)]
    generalize e : context.project_context_loop0.body catalog a boundaries anchor profile budget region ⟨k :: rest⟩ fs ks omitted = r
    cases r with
    | fail _ => rfl
    | exhausted => rfl
    | ok r =>
      cases r with
      | done _ => rfl
      | cont x =>
        obtain ⟨it, fs', ks', om'⟩ := x
        obtain rfl : it = ⟨rest⟩ := moves e
        exact ih (fun _ m => sub (List.mem_cons_of_mem _ m)) fs' ks' om'
end

/-- Two contexts read alike, each through the key sets of its own response: the same claims in the same order. -/
structure Unmoved (setsA setsB : List context.KeySet) (c d : context.Context) : Prop where
  omitted : c.descendants_omitted = d.descendants_omitted
  claims : List.Forall₂ (fun g h => g.scope = h.scope ∧ g.kind = h.kind ∧ g.holes = h.holes ∧
    ∃ s ∈ setsA, ∃ t ∈ setsB, s.id = g.key_set ∧ t.id = h.key_set ∧ s.keys = t.keys) c.claims.val d.claims.val

theorem Unmoved.grow {x x' y y' c d} (h : Unmoved x y c d) (more : ∀ s ∈ x, s ∈ x') (more' : ∀ s ∈ y, s ∈ y') :
    Unmoved x' y' c d :=
  ⟨h.omitted, h.claims.imp fun _ _ ⟨e1, e2, e3, s, ms, t, mt, e⟩ => ⟨e1, e2, e3, s, more s ms, t, more' t mt, e⟩⟩

private theorem pairs {α β : Type} {f : α → β} {P Q : α → Prop} {xs ys : List α} (e : xs.map f = ys.map f)
    (px : ∀ x ∈ xs, P x) (py : ∀ y ∈ ys, Q y) : List.Forall₂ (fun x y => f x = f y ∧ P x ∧ Q y) xs ys := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => exact .nil
    | cons _ _ => simp at e
  | cons x xs ih => cases ys with
    | nil => simp at e
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at e
      exact .cons ⟨e.1, px x List.mem_cons_self, py y List.mem_cons_self⟩
        (ih e.2 (fun x m => px x (List.mem_cons_of_mem _ m)) fun y m => py y (List.mem_cons_of_mem _ m))

/-- What every set of rules the server projects satisfies. -/
structure Projectable (catalog : descriptor.Catalog) (boundaries : Slice policy.document.Boundary) (pools : Nat)
    (rules : Slice policy.Rule) : Prop where
  scopes : ∀ r ∈ rules.val, Canonical r.scope
  room : 512 * rules.val.length + 70000 < UScalarTy.Usize.size
  wide : pools * (catalog.keys.val.length * (rules.val.length + 1)) + 2 < UScalarTy.Usize.size
  bounded : Bounded boundaries rules.val

section
variable {catalog : descriptor.Catalog} {a b : Slice policy.Rule} {boundaries : Slice policy.document.Boundary}

theorem context_same {anchor : name.Name} (distinct : (catalog.keys.val.map (·.permission.key)).Nodup) (ca : Canonical anchor)
    {n m} (ua : Projectable catalog boundaries n a) (ub : Projectable catalog boundaries m b) (requested : Slice name.Name) (profile budget)
    (apart : Unaffected catalog boundaries a.val b.val anchor) {setsA setsB outA outB : alloc.vec.Vec context.KeySet} {c d}
    (ta : Table setsA.val) (tb : Table setsB.val)
    (wa : setsA.val.length + catalog.keys.val.length * (a.val.length + 1) + 2 < UScalarTy.Usize.size)
    (wb : setsB.val.length + catalog.keys.val.length * (b.val.length + 1) + 2 < UScalarTy.Usize.size)
    (runA : context.project_context catalog a boundaries anchor requested profile budget setsA = .ok (c, outA))
    (runB : context.project_context catalog b boundaries anchor requested profile budget setsB = .ok (d, outB)) :
    Unmoved outA.val outB.val c d := by
  obtain ⟨region, _, rr, same, rl⟩ := Enforcement.exactly anchor
  have here := (rl region).mpr same
  obtain ⟨⟨fs, ks, omitted⟩, r0, g, _⟩ := swept (boundaries := boundaries) (profile := profile) (budget := budget)
    distinct ca ua.scopes region here ua.room (by omega)
  obtain ⟨⟨fs', ks', omitted'⟩, r1, g', _⟩ := swept (boundaries := boundaries) (profile := profile) (budget := budget)
    distinct ca ub.scopes region here ub.room (by omega)
  have eq := sweep_same distinct ca ua.scopes ub.scopes ua.room ub.room ua.bounded ub.bounded here profile budget apart
    (alloc.vec.Vec.new Form) (alloc.vec.Vec.new (alloc.vec.Vec Str)) false
  rw [r0, r1] at eq
  cases eq
  obtain ⟨out, claims, r2, tab, _, _, shapes, named, _⟩ := numbered fs ks g setsA ta (by omega)
  obtain ⟨out', claims', r3, tab', _, _, shapes', named', _⟩ := numbered fs ks g' setsB tb (by omega)
  have copy : alloc.slice.Slice.to_vec name.Name.Insts.CoreCloneClone requested = .ok requested :=
    alloc.vec.CloneVec.clone_eq_self_iff.mpr fun n _ => nameClone n
  have ks_ : descriptor.Catalog.impl.keys catalog = .ok catalog.keys := rfl
  unfold context.project_context at runA runB
  simp only [rr, ks_, core.slice.Slice.iter, r0, r2, nameClone, copy, bind_ok] at runA
  simp only [rr, ks_, core.slice.Slice.iter, r1, r3, nameClone, copy, bind_ok] at runB
  cases runA
  cases runB
  refine ⟨rfl, (pairs (shapes.trans shapes'.symm) (fun g m => And.intro m (named g m)) named').imp ?_⟩
  rintro x y ⟨e, ⟨mx, s, ms, is, ks1⟩, t, mt, it, ks2⟩
  have told (k : Str) : k ∈ s.keys.val ↔ k ∈ t.keys.val := by
    obtain ⟨i, hi⟩ := List.getElem?_of_mem (shapes ▸ List.mem_map_of_mem mx : shape x ∈ fs.val)
    have li := (List.getElem?_eq_some_iff.mp hi).1
    have hk := List.getElem?_eq_getElem (show i < ks.val.length from g.even ▸ li)
    rw [ks1, ks2, ← e, ← g.mem i _ _ hi hk, ← g'.mem i _ _ hi hk]
  have keys : s.keys = t.keys := Slice.val_inj (sorted_unique (tab.sorted s ms).1 (tab'.sorted t mt).1 told)
  simp only [shape, Prod.mk.injEq] at e
  exact ⟨e.1, e.2.1, e.2.2, s, ms, t, mt, is, it, keys⟩

/-- Contexts of two replies at one anchor. -/
def Paired (catalog : descriptor.Catalog) (boundaries : Slice policy.document.Boundary) (a b : List policy.Rule)
    (setsA setsB : List context.KeySet) (c d : context.Context) : Prop :=
  c.anchor = d.anchor ∧ c.requested_anchors = d.requested_anchors ∧
    (Unaffected catalog boundaries a b c.anchor → Unmoved setsA setsB c d)

private theorem one_fits {s p k z : Nat} (h : s + (p + k) + 2 < z) : s + k + 2 < z := by omega
private theorem rest_fits {s o p k z : Nat} (h : s + (p + k) + 2 < z) (g : o ≤ s + k) : o + p + 2 < z := by omega

theorem contexts_same (distinct : (catalog.keys.val.map (·.permission.key)).Nodup) {n m} (ua : Projectable catalog boundaries n a)
    (ub : Projectable catalog boundaries m b) (profile budget) (pools : List Pool) (names : ∀ g ∈ pools, Canonical g.1)
    (csA csB : alloc.vec.Vec context.Context) (setsA setsB : alloc.vec.Vec context.KeySet) {x y}
    (ta : Table setsA.val) (tb : Table setsB.val)
    (wa : setsA.val.length + pools.length * (catalog.keys.val.length * (a.val.length + 1)) + 2 < UScalarTy.Usize.size)
    (wb : setsB.val.length + pools.length * (catalog.keys.val.length * (b.val.length + 1)) + 2 < UScalarTy.Usize.size)
    {basis : Str} {proofs : Slice server.cache.SharedProof} {now expires : freshness.Timestamp}
    (fresh : ∀ a p, ¬ ContextReuse.Stands basis proofs.val now a p) (doneA doneB : alloc.vec.Vec Std.Usize)
    (runA : context.project_loop1 ⟨pools⟩ catalog a boundaries basis proofs now expires profile budget csA setsA doneA = .ok x)
    (runB : context.project_loop1 ⟨pools⟩ catalog b boundaries basis proofs now expires profile budget csB setsB doneB = .ok y) :
    x.1 = expires ∧ y.1 = expires ∧
    ∃ moreA moreB, x.2.1.val = csA.val ++ moreA ∧ y.2.1.val = csB.val ++ moreB ∧ setsA.val <+: x.2.2.1.val ∧ setsB.val <+: y.2.2.1.val ∧
      List.Forall₂ (Paired catalog boundaries a.val b.val x.2.2.1.val y.2.2.1.val) moreA moreB := by
  let bodyOf (rules : Slice policy.Rule) := fun (s : core.slice.iter.Iter Pool × freshness.Timestamp × alloc.vec.Vec context.Context ×
      alloc.vec.Vec context.KeySet × alloc.vec.Vec Std.Usize) =>
    context.project_loop1.body catalog rules boundaries basis proofs now profile budget s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2
  have openA (rules pools cs sets done) : context.project_loop1 ⟨pools⟩ catalog rules boundaries basis proofs now expires profile budget cs sets done =
      iterate (bodyOf rules) (pools.length + 1) (⟨pools⟩, expires, cs, sets, done) := rfl
  rw [openA] at runA runB
  have missed (anchor : name.Name) : server.cache.find proofs basis anchor now = .ok none := by
    obtain ⟨o, run, law⟩ := ContextReuse.stands_exact proofs basis anchor now
    cases o with
    | none => exact run
    | some i => obtain ⟨p, _, st⟩ := law; exact absurd st (fresh _ p)
  induction pools generalizing csA csB setsA setsB doneA doneB with
  | nil =>
    simp only [iterate, bodyOf, context.project_loop1.body, core.slice.iter.IteratorSliceIter.next_nil, bind_ok] at runA runB
    cases runA; cases runB
    exact ⟨rfl, rfl, [], [], by simp, by simp, List.prefix_rfl, List.prefix_rfl, .nil⟩
  | cons g rest ih =>
    obtain ⟨anchor, requested⟩ := g
    have ca := names _ List.mem_cons_self
    have ca : Canonical anchor := ca
    simp only [List.length_cons, Nat.succ_mul] at wa wb
    obtain ⟨c, outA, goA, da, qa, ta', extA, sizeA, _⟩ := project_context_exact catalog a boundaries anchor requested profile
      budget setsA distinct ca ua.scopes ta ua.room (one_fits wa)
    obtain ⟨d, outB, goB, db, qb, tb', extB, sizeB, _⟩ := project_context_exact catalog b boundaries anchor requested profile
      budget setsB distinct ca ub.scopes tb ub.room (one_fits wb)
    rw [List.length_cons] at runA runB
    have stepOf {rules : Slice policy.Rule} {cs : alloc.vec.Vec context.Context} {sets out : alloc.vec.Vec context.KeySet} {done : alloc.vec.Vec Std.Usize} {c z}
        (go : context.project_context catalog rules boundaries anchor requested profile budget sets = .ok (c, out))
        (run : iterate (bodyOf rules) (rest.length + 1 + 1) (⟨(anchor, requested) :: rest⟩, expires, cs, sets, done) = .ok z) :
        ∃ (cs' : alloc.vec.Vec context.Context) (done' : alloc.vec.Vec Std.Usize), cs'.val = cs.val ++ [c] ∧
          iterate (bodyOf rules) (rest.length + 1) (⟨rest⟩, expires, cs', out, done') = .ok z := by
      have turn : bodyOf rules (⟨(anchor, requested) :: rest⟩, expires, cs, sets, done) =
          (do let done' ← done.push cs.len; let cs' ← cs.push c; Result.ok (ControlFlow.cont (⟨rest⟩, expires, cs', out, done'))) := by
        simp only [bodyOf, context.project_loop1.body, core.slice.iter.IteratorSliceIter.next_cons, bind_ok,
          alloc.vec.Vec.deref_eq, missed, go]
      rw [iterate, turn] at run
      cases d : done.push cs.len with
      | fail _ => rw [d] at run; cases run
      | exhausted => rw [d] at run; cases run
      | ok done' =>
      cases e : cs.push c with
      | ok cs' =>
        simp only [d, e, bind_ok] at run
        exact ⟨cs', done', alloc.vec.Vec.push_eq_ok_iff.mp e, run⟩
      | fail _ => rw [d, bind_ok, e] at run; cases run
      | exhausted => rw [d, bind_ok, e] at run; cases run
    obtain ⟨csA', doneA', eA, runA⟩ := stepOf goA runA
    obtain ⟨csB', doneB', eB, runB⟩ := stepOf goB runB
    obtain ⟨lastA, lastB, moreA, moreB, xA, xB, preA, preB, all⟩ := ih (fun g m => names g (List.mem_cons_of_mem _ m)) csA' csB' outA outB
      ta' tb' (rest_fits wa sizeA) (rest_fits wb sizeB) doneA' doneB' runB runA
    have xA : x.2.1.val = csA.val ++ c :: moreA := by rw [xA, eA, List.append_assoc, List.singleton_append]
    have xB : y.2.1.val = csB.val ++ d :: moreB := by rw [xB, eB, List.append_assoc, List.singleton_append]
    refine ⟨lastA, lastB, c :: moreA, d :: moreB, xA, xB, extA.trans preA, extB.trans preB, .cons ⟨?_, ?_, ?_⟩ all⟩
    · rw [da.here, db.here]
    · rw [qa, qb]
    · rw [da.here]
      intro apart
      have here := context_same distinct ca ua ub requested profile budget apart ta tb (one_fits wa) (one_fits wb) goA goB
      exact here.grow (fun _ m => preA.subset m) fun _ m => preB.subset m

/-- Two replies to one query. Either both refuse it alike, or both answer it with the same stamp and profile, one
    context for each of the same anchors, and the same claims at every anchor the change does not reach. -/
def Alike (catalog : descriptor.Catalog) (boundaries : Slice policy.document.Boundary) (a b : List policy.Rule) :
    Checked context.Response → Checked context.Response → Prop
  | .Err e, .Err f => e = f
  | .Ok r, .Ok s => r.stamp = s.stamp ∧ r.profile = s.profile ∧ r.discarded = s.discarded ∧
      List.Forall₂ (Paired catalog boundaries a b r.key_sets.val s.key_sets.val) r.contexts.val s.contexts.val
  | _, _ => False

/-- The reply, without the places of the contexts that were computed for it. -/
def Reply (x : Checked (context.Response × alloc.vec.Vec Std.Usize)) : Checked context.Response :=
  match x with
  | .Ok (r, _) => .Ok r
  | .Err e => .Err e

/-- No stored proof is used in either projection, so the two depend on nothing but the rules they are given. -/
theorem project_same (distinct : (catalog.keys.val.map (·.permission.key)).Nodup) (q : context.Query)
    (snapshot : context.Snapshot) (etag subject : Str) (aliases : Slice alias.Alias) (mode : context.Projection)
    (anchors : ∀ n ∈ q.anchors.val, Canonical n) (targets : Targets (.Verified aliases))
    (ua : Projectable catalog boundaries q.anchors.val.length a) (ub : Projectable catalog boundaries q.anchors.val.length b)
    {basis : Str} {proofs : Slice server.cache.SharedProof} {now : freshness.Timestamp}
    (fresh : ∀ a p, ¬ ContextReuse.Stands basis proofs.val now a p) {x y}
    (runA : context.project catalog a q snapshot etag subject aliases mode boundaries basis proofs now = .ok x)
    (runB : context.project catalog b q snapshot etag subject aliases mode boundaries basis proofs now = .ok y) :
    Alike catalog boundaries a.val b.val (Reply x) (Reply y) := by
  obtain ⟨admitted, rq, lq⟩ := validate_query_exact catalog q aliases anchors targets
  unfold context.project at runA runB
  obtain ⟨r, r0, runA⟩ := ShapeBound.bind_ok_iff.mp runA
  cases rq.symm.trans r0
  simp only [r0, bind_ok] at runB
  cases admitted with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at runA runB
    cases runA; cases runB; exact rfl
  | Ok service =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at runA runB
    obtain ⟨v, r1, runA⟩ := ShapeBound.bind_ok_iff.mp runA
    simp only [r1, bind_ok] at runB
    cases v with
    | false => cases runA; cases runB; exact rfl
    | true =>
      simp only [ite_true] at runA runB
      obtain ⟨t, r2, runA⟩ := ShapeBound.bind_ok_iff.mp runA
      simp only [r2, bind_ok] at runB
      cases t with
      | Err e =>
        simp only [bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at runA runB
        cases runA; cases runB; exact rfl
      | Ok token =>
        simp only [bind_ok] at runA runB
        obtain ⟨expires, r3, runA⟩ := ShapeBound.bind_ok_iff.mp runA
        obtain ⟨profile, r4, runA⟩ := ShapeBound.bind_ok_iff.mp runA
        simp only [r3, r4, bind_ok] at runB
        obtain ⟨pools, rp, lp⟩ := resolve_anchors_exact catalog q.anchors aliases anchors targets
          (by obtain ⟨_, _, _, few, _⟩ := lq
              have : 1026 < UScalarTy.Usize.size := by decide
              omega)
        have tail (budget : Option Std.Usize) {x y}
            (finish : Slice policy.Rule → Result (Checked (context.Response × alloc.vec.Vec Std.Usize)))
            (is_ : ∀ rules, finish rules = (do
              let cf2 ← core.result.Result.Insts.CoreOpsTry.branch pools
              match cf2 with
              | core.ops.control_flow.ControlFlow.Continue val2 =>
                let s1 := alloc.vec.Vec.deref val2
                let iter ← core.slice.Slice.iter s1
                let (last, contexts, key_sets, computed) ← context.project_loop1 iter catalog rules boundaries basis proofs now expires profile budget
                  (alloc.vec.Vec.new context.Context) (alloc.vec.Vec.new context.KeySet) (alloc.vec.Vec.new Std.Usize)
                let s2 ← alloc.string.String.clone etag
                let s3 ← alloc.string.String.clone subject
                Result.ok (core.result.Result.Ok ((⟨⟨service, s2, s3, token, last⟩, profile, key_sets, contexts,
                  (⟨0, by decide⟩ : Std.Usize)⟩ : context.Response), computed))
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (context.Response × alloc.vec.Vec Std.Usize)
                  (core.convert.FromSame context.ContextError) residual))
            (runA : finish a = .ok x) (runB : finish b = .ok y) : Alike catalog boundaries a.val b.val (Reply x) (Reply y) := by
          rw [is_] at runA runB
          cases pools with
          | Err e =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at runA runB
            cases runA; cases runB; exact rfl
          | Ok pools =>
            obtain ⟨_, _, count, own, _⟩ := id lp
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, core.slice.Slice.iter] at runA runB
            obtain ⟨⟨lastA, csA, setsA, doneA⟩, goA, runA⟩ := ShapeBound.bind_ok_iff.mp runA
            obtain ⟨⟨lastB, csB, setsB, doneB⟩, goB, runB⟩ := ShapeBound.bind_ok_iff.mp runB
            simp only [textClone, bind_ok] at runA runB
            cases runA; cases runB
            have fits {rules : Slice policy.Rule} (u : Projectable catalog boundaries q.anchors.val.length rules) :
                (alloc.vec.Vec.new context.KeySet).val.length +
                  pools.val.length * (catalog.keys.val.length * (rules.val.length + 1)) + 2 < UScalarTy.Usize.size := by
              have := u.wide
              have := Nat.mul_le_mul_right (catalog.keys.val.length * (rules.val.length + 1)) count
              simp only [alloc.vec.Vec.new, List.length_nil]; omega
            obtain ⟨endA, endB, moreA, moreB, eA, eB, _, _, all⟩ := contexts_same distinct ua ub profile budget pools.val
              (fun g m => (own g m).1) _ _ _ _ .nil .nil (fits ua) (fits ub) fresh _ _ goA goB
            have endA : lastA = expires := endA
            have endB : lastB = expires := endB
            subst endA; subst endB
            refine ⟨rfl, rfl, rfl, ?_⟩
            have eA : csA.val = moreA := eA
            have eB : csB.val = moreB := eB
            show List.Forall₂ _ csA.val csB.val
            rw [eA, eB]; exact all
        cases mode with
        | Declarations => cases runA; cases runB; exact rfl
        | Direct =>
          simp only [alloc.vec.Vec.deref_eq, rp, bind_ok] at runA runB
          exact tail none (fun rules => _) (fun _ => rfl) runA runB
        | Indexed m budget =>
          simp only [alloc.vec.Vec.deref_eq, rp, bind_ok] at runA runB
          exact tail budget (fun rules => _) (fun _ => rfl) runA runB

#print axioms project_same
end
end AuthzProof.PrivateUnseen
