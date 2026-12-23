module
public import AuthzProof.ProjectionMerge

/-! §3.6. The claims of one key at one anchor, stated on rule scopes and names
    alone. A scoped claim starts where the verdict changes and stops at the
    nearest changes below. A grant-shaped claim is a hole-free ALLOW over a scope
    beneath which nothing differs, at the highest scope where that is so. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
set_option linter.deprecated.syntax false

namespace AuthzProof.ProjectionClaims
open Triple ContextWire ContextProjectionGeometry ContextLaws NameOrder ProjectionTree ProjectionCells
  ProjectionMerge Hierarchy

/-- One claim: its kind, its scope and its holes. -/
abbrev Claim := context.Kind × name.Name × alloc.vec.Vec context.Scope

section
variable (rules : List policy.Rule) (key : Str) (anchor : name.Name)

/-- The rules give both scopes the same verdict. -/
def Same (a b : name.Name) : Prop := ∀ k, CellVerdict rules key a k ↔ CellVerdict rules key b k

/-- The nearest start strictly above `s`. -/
def Encloses (e s : name.Name) : Prop :=
  Starts rules key anchor e ∧ StrictBelow e s ∧
    ∀ r, Starts rules key anchor r → StrictBelow r s → r = e ∨ StrictBelow r e

/-- Nothing below `s` has another verdict. -/
def Uniform (s : name.Name) : Prop :=
  ∀ r, Starts rules key anchor r → StrictBelow s r → Same rules key r s

/-- A nearest start below `s` with another verdict. -/
def Turn (s h : name.Name) : Prop :=
  Starts rules key anchor h ∧ StrictBelow s h ∧ ¬ Same rules key h s ∧
    ∀ r, Starts rules key anchor r → StrictBelow s r → StrictBelow r h → Same rules key r s

/-- Holes are listed once each in name order, each typed by what it names. -/
def Holes (catalog : descriptor.Catalog) (among : name.Name → Prop) (holes : List context.Scope) : Prop :=
  holes.Pairwise (Lt holeKey) ∧ ∀ t, t ∈ holes ↔ ∃ n, among n ∧ Tag catalog n t

/-- **The claims §3.6 asks for.** -/
def Claimed (catalog : descriptor.Catalog) (entry : descriptor.Key) (profile : context.Profile) (c : Claim) : Prop :=
  Starts rules key anchor c.2.1 ∧ CellVerdict rules key c.2.1 c.1 ∧ IntersectsKey entry c.2.1 c.2.2 ∧
  match profile with
  | .ScopedClaims => (∀ e, Encloses rules key anchor e c.2.1 → ¬ Same rules key c.2.1 e) ∧
      Holes catalog (Turn rules key anchor c.2.1) c.2.2.val
  | .GrantShaped => c.1 = .Allow ∧ c.2.2.val = [] ∧ Uniform rules key anchor c.2.1 ∧
      ∀ e, Encloses rules key anchor e c.2.1 → ¬ Uniform rules key anchor e
end

theorem Tag.unique {catalog n a b} (h : Tag catalog n a) (g : Tag catalog n b) : a = b := by
  cases a <;> cases b <;> simp only [Tag] at h g
  · rfl
  · exact absurd h g.2.1
  · exact absurd h g.2.1
  · exact absurd g h.2.1
  · rw [h.1, g.1]
  · exact absurd g.2.2 h.2.2
  · exact absurd g h.2.1
  · exact absurd h.2.2 g.2.2
  · rw [h.1, g.1]

theorem Tag.key {catalog n t} (cn : Canonical n) (h : Tag catalog n t) : holeKey t = path n := by
  cases t with
  | Root =>
    have e : path n = spelling n.segments.val := represented cn
    rw [e, show n.segments.val = [] from h]; rfl
  | Resource m | Collection m => exact congrArg path h.1

theorem Tag.canonical {catalog n t} (cn : Canonical n) (h : Tag catalog n t) : Canonical (ScopeName t) := by
  cases t with
  | Root => exact .inl ⟨rfl, rfl⟩
  | Resource m | Collection m => exact (show m = n from h.1) ▸ cn

theorem Holes.unique {catalog among a b} (h : Holes catalog among a) (g : Holes catalog among b) : a = b :=
  sorted_unique h.1 g.1 fun t => (h.2 t).trans (g.2 t).symm

theorem Claimed.unique {rules key anchor catalog entry profile} {a b : Claim}
    (h : Claimed rules key anchor catalog entry profile a) (g : Claimed rules key anchor catalog entry profile b)
    (same : a.2.1 = b.2.1) : a = b := by
  obtain ⟨k, n, hs⟩ := a
  obtain ⟨k', n', hs'⟩ := b
  dsimp only at same
  subst same
  have e : k = k' := h.2.1.unique g.2.1
  subst e
  have holes : hs = hs' := by
    apply Slice.val_inj
    cases profile with
    | GrantShaped => exact h.2.2.2.2.1.trans g.2.2.2.2.1.symm
    | ScopedClaims => exact h.2.2.2.2.unique g.2.2.2.2
  rw [holes]

/-! ## From cells to names -/

section
variable {rules : List policy.Rule} {key : Str} {anchor : name.Name} {base : List context.Cell}
  (ro : Roster rules key anchor base)
include ro

theorem at_start {n} (h : Starts rules key anchor n) : ∃ (i : Nat) (c : context.Cell), base[i]? = some c ∧ c.name = n := by
  obtain ⟨c, m, e⟩ := List.mem_map.mp ((ro.mem n).mpr h)
  obtain ⟨i, hi⟩ := List.getElem?_of_mem m
  exact ⟨i, c, hi, e⟩

theorem verdict_same {i j : Nat} {a b : context.Cell} (hi : base[i]? = some a) (hj : base[j]? = some b) :
    Verdict base i = Verdict base j ↔ Same rules key a.name b.name := by
  have va := ro.verdict a (List.mem_of_getElem? hi)
  have vb := ro.verdict b (List.mem_of_getElem? hj)
  rw [Verdict.of hi, Verdict.of hj, Option.some.injEq]
  constructor
  · intro e k
    exact ⟨fun h => h.unique va ▸ e ▸ vb, fun h => h.unique vb ▸ e.symm ▸ va⟩
  · intro h; exact ((h _).mp va).unique vb

omit ro in
theorem above_iff {i j : Nat} {a b : context.Cell} (hi : base[i]? = some a) (hj : base[j]? = some b) :
    Above base i j ↔ StrictBelow a.name b.name := by
  constructor
  · rintro ⟨x, y, hx, hy, h⟩; rw [hi] at hx; rw [hj] at hy; cases hx; cases hy; exact h
  · exact fun h => ⟨a, b, hi, hj, h⟩

theorem uniform_iff {i : Nat} {a : context.Cell} (hi : base[i]? = some a) :
    ¬ Mixed (Above base) (Verdict base) i ↔ Uniform rules key anchor a.name := by
  constructor
  · intro no r st below
    obtain ⟨j, c, hj, rfl⟩ := at_start ro st
    exact Classical.byContradiction fun ne =>
      no ⟨j, (above_iff hi hj).mpr below, mt (verdict_same ro hj hi).mp ne⟩
  · rintro all ⟨j, up, ne⟩
    obtain ⟨x, y, hx, hy, h⟩ := up
    rw [hi] at hx; cases hx
    exact ne ((verdict_same ro hy hi).mpr (all _ (ro.start hy) h))

theorem encloses_iff {i j : Nat} {a b : context.Cell} (hi : base[i]? = some a) (hj : base[j]? = some b) :
    Parent (Above base) i j ↔ Encloses rules key anchor a.name b.name := by
  constructor
  · rintro ⟨up, near⟩
    refine ⟨ro.start hi, (above_iff hi hj).mp up, fun r st below => ?_⟩
    obtain ⟨k, c, hk, rfl⟩ := at_start ro st
    rcases near k ((above_iff hk hj).mpr below) with rfl | h
    · rw [hi] at hk; cases hk; exact .inl rfl
    · exact .inr ((above_iff hk hi).mp h)
  · rintro ⟨_, up, near⟩
    refine ⟨(above_iff hi hj).mpr up, fun k below => ?_⟩
    obtain ⟨x, y, hx, hy, h⟩ := below
    rw [hj] at hy; cases hy
    rcases near _ (ro.start hx) h with e | h
    · exact .inl (ro.same hx hi e)
    · exact .inr ((above_iff hx hi).mpr h)

theorem turn_iff {i j : Nat} {a b : context.Cell} (hi : base[i]? = some a) (hj : base[j]? = some b) :
    Turns (Above base) (Verdict base) i j ↔ Turn rules key anchor a.name b.name := by
  constructor
  · rintro ⟨up, ne, same⟩
    refine ⟨ro.start hj, (above_iff hi hj).mp up, mt (verdict_same ro hj hi).mpr ne, fun r st h g => ?_⟩
    obtain ⟨k, c, hk, rfl⟩ := at_start ro st
    exact (verdict_same ro hk hi).mp (same k ((above_iff hi hk).mpr h) ((above_iff hk hj).mpr g))
  · rintro ⟨_, up, ne, same⟩
    refine ⟨(above_iff hi hj).mpr up, mt (verdict_same ro hj hi).mp ne, fun k h g => ?_⟩
    obtain ⟨x, y, hx, hy, h'⟩ := h
    rw [hi] at hx; cases hx
    exact (verdict_same ro hy hi).mpr (same _ (ro.start hy) h' ((above_iff hy hj).mp g))
end

/-! ## Holes -/

theorem collected (catalog : descriptor.Catalog) (kids : Slice Std.Usize) (cells : alloc.vec.Vec context.Cell)
    (removed : alloc.vec.Vec Bool) (nodup : kids.val.Nodup)
    (here : ∀ d ∈ kids.val, removed.val[d.val]? = some false ∧ ∃ c, cells.val[d.val]? = some c ∧ Canonical c.name)
    (apart : ∀ a ∈ kids.val, ∀ b ∈ kids.val, ∀ x y, cells.val[a.val]? = some x → cells.val[b.val]? = some y →
      x.name = y.name → a = b)
    (room : kids.val.length + 2 < UScalarTy.Usize.size) :
    ∃ hs, context.collect_sorted_holes catalog kids cells removed = .ok hs ∧ hs.val.length ≤ kids.val.length ∧
      Holes catalog (fun n => ∃ d ∈ kids.val, ∃ c, cells.val[d.val]? = some c ∧ c.name = n) hs.val := by
  have walk : ⦃⌜True⌝⦄ context.collect_sorted_holes_loop catalog kids cells removed
        (alloc.vec.Vec.new context.Scope) ⟨0, by decide⟩
      ⦃⇓ hs => ⌜hs.val.length ≤ kids.val.length ∧
        Holes catalog (fun n => ∃ d ∈ kids.val, ∃ c, cells.val[d.val]? = some c ∧ c.name = n) hs.val⌝⦄ := by
    refine loop_total (σ := alloc.vec.Vec context.Scope × Std.Usize)
      (fun s => s.2.val ≤ kids.val.length ∧ s.1.val.length ≤ s.2.val ∧
        Holes catalog (fun n => ∃ d ∈ kids.val.take s.2.val, ∃ c, cells.val[d.val]? = some c ∧ c.name = n) s.1.val)
      (fun s => kids.val.length - s.2.val)
      (fun hs : alloc.vec.Vec context.Scope => hs.val.length ≤ kids.val.length ∧
        Holes catalog (fun n => ∃ d ∈ kids.val, ∃ c, cells.val[d.val]? = some c ∧ c.name = n) hs.val) ?_ _
      ⟨Nat.zero_le _, by simp, by simp [Holes]⟩ (by simp [LoopBound.steps]; omega)
    rintro ⟨hs, i⟩ ⟨le, size, sorted, mem⟩
    dsimp only at le size sorted mem ⊢
    refine total_iff.mpr fun _ => ?_
    unfold context.collect_sorted_holes_loop.body
    by_cases lt : i < Slice.len kids
    case neg =>
      have : kids.val.length ≤ i.val := outside (v := kids) lt
      simp only [lt, ite_false]
      rw [List.take_of_length_le this] at mem
      exact ⟨_, rfl, by omega, sorted, mem⟩
    have within : i.val < kids.val.length := (inside kids i).mp lt
    obtain ⟨d, run, got⟩ := total (slice_index_spec kids i) within
    have dm := List.mem_of_getElem? got
    obtain ⟨stay, c, hc, cc⟩ := here d dm
    have r1 : Slice.index_usize removed d = .ok false := by
      have h := known stay; rwa [alloc.vec.Vec.index_usize_eq, alloc.vec.Vec.deref_eq] at h
    have r2 : Slice.index_usize cells d = .ok c := by
      have h := known hc; rwa [alloc.vec.Vec.index_usize_eq, alloc.vec.Vec.deref_eq] at h
    obtain ⟨t, tagged, tag⟩ := scope_kind_exact catalog c.name
    have fresh : ∀ h ∈ hs.val, holeKey h ≠ holeKey t := by
      intro h m e
      obtain ⟨n, ⟨d', m', c', hc', rfl⟩, tag'⟩ := (mem h).mp m
      obtain ⟨_, c'', hc'', cc'⟩ := here d' (List.mem_of_mem_take m')
      rw [hc'] at hc''; cases hc''
      have same : c'.name = c.name := name_inj cc' cc ((Tag.key cc' tag').symm.trans (e.trans (Tag.key cc tag)))
      have := apart d' (List.mem_of_mem_take m') d dm _ _ hc' hc same
      subst this
      obtain ⟨j, hj⟩ := List.getElem?_of_mem m'
      rw [List.getElem?_take] at hj
      split at hj
      · rename_i jl
        obtain ⟨jb, je⟩ := List.getElem?_eq_some_iff.mp hj
        obtain ⟨ib, ie⟩ := List.getElem?_eq_some_iff.mp got
        have := (List.Nodup.getElem_inj_iff nodup).mp (je.trans ie.symm)
        omega
      · cases hj
    obtain ⟨ys, put, sorted', mem', size'⟩ := insert_hole hs t sorted fresh (by omega)
    have next := UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) (by show i.val + 1 < _; omega)
    simp only [lt, ite_true, run, r1, r2, bind_ok, Bool.false_eq_true, ite_false, tagged, put, next]
    refine ⟨_, rfl, ⟨within, by show ys.val.length ≤ i.val + 1; omega, sorted', fun x => ?_⟩,
      by show _ - (i.val + 1) < _; omega⟩
    show x ∈ ys.val ↔ ∃ n, (∃ d ∈ kids.val.take (i.val + 1), _) ∧ _
    rw [mem', mem, List.take_add_one, got]
    constructor
    · rintro (⟨n, ⟨d', m', r⟩, tg⟩ | rfl)
      · exact ⟨n, ⟨d', by simp [m'], r⟩, tg⟩
      · exact ⟨c.name, ⟨d, by simp, c, hc, rfl⟩, tag⟩
    · rintro ⟨n, ⟨d', m', c', hc', rfl⟩, tg⟩
      rcases List.mem_append.mp m' with m' | m'
      · exact .inl ⟨_, ⟨d', m', c', hc', rfl⟩, tg⟩
      · obtain rfl : d' = d := by simpa using m'
        rw [hc] at hc'; cases hc'
        exact .inr (Tag.unique tg tag)
  unfold context.collect_sorted_holes
  exact total walk trivial

/-! ## Emission -/

/-- Only a grant-shaped cell must take in all of its children or none. -/
def wholeOnly : context.Profile → Bool
  | .GrantShaped => true
  | .ScopedClaims => false

theorem canonical_ids {n : name.Name} (cn : Canonical n) (p : domain.Pattern) : ValidPrefixIDs p n :=
  fun _ hs _ _ _ => (NameBytes.limits cn).2.2.2 _ (List.getElem_mem hs)

theorem canonical_holes {hs : List context.Scope} (all : ∀ t ∈ hs, Canonical (ScopeName t)) :
    Region.ValidHoles (hs.map ScopeName) := by
  intro h m seg ms
  obtain ⟨t, mt, rfl⟩ := List.mem_map.mp m
  exact (NameBytes.limits (all t mt)).2.2.2 _ ms

theorem emptyTest {α : Type} (v : alloc.vec.Vec α) :
    ∃ r, alloc.vec.Vec.is_empty v = .ok r ∧ (r = true ↔ v.val = []) :=
  ⟨v.val.isEmpty, by rw [alloc.vec.Vec.is_empty, alloc.vec.Vec.len_val]; cases v.val <;> rfl, by simp⟩

section
variable {rules : List policy.Rule} {key : Str} {anchor : name.Name} {base : List context.Cell}

/-- What one surviving cell contributes: its claim, if §3.6 has one there. -/
private theorem emitted (ro : Roster rules key anchor base) (ca : Canonical anchor)
    (canon : ∀ r ∈ rules, Canonical r.scope) (catalog : descriptor.Catalog) (entry : descriptor.Key)
    (found : descriptor.Catalog.key catalog key = .ok (some entry)) (profile : context.Profile)
    (cells : alloc.vec.Vec context.Cell) (removed : alloc.vec.Vec Bool)
    (inv : Merged (wholeOnly profile) base 0 cells.val removed.val)
    (room : 512 * base.length + 65600 < UScalarTy.Usize.size)
    (out : alloc.vec.Vec Claim) (size : out.val.length + 1 < UScalarTy.Usize.size) (i : Std.Usize)
    (b : context.Cell) (hb : base[i.val]? = some b) :
    ∃ out', context.project_key_loop5.body catalog key profile cells removed out i =
        .ok (.cont (out', ⟨i.val + 1, by have := (List.getElem?_eq_some_iff.mp hb).1; omega⟩)) ∧
      ((out' = out ∧ ∀ c, c.2.1 = b.name → ¬ Claimed rules key anchor catalog entry profile c) ∨
        ∃ c, c.2.1 = b.name ∧ Claimed rules key anchor catalog entry profile c ∧ out'.val = out.val ++ [c]) := by
  have fo := ro.forest ca canon
  have ib := (List.getElem?_eq_some_iff.mp hb).1
  have ll := inv.filled.1
  have cb := (ro.start hb).canonical ca canon
  obtain ⟨cell, hc, nm, kd, nodup, kidMem⟩ := inv.filled.get hb
  have kidMem : ∀ d : Std.Usize, d ∈ cell.children.val ↔ Rest (wholeOnly profile) (Above base) (Verdict base) i.val d.val :=
    fun d => by have h := kidMem d; rwa [ite_eq_left (Nat.zero_le _)] at h
  have next := UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) (by show i.val + 1 < _; omega)
  have inC : i < cells.len := (inside _ _).mpr (by omega)
  obtain ⟨r, hr⟩ : ∃ r, removed.val[i.val]? = some r := ⟨_, List.getElem?_eq_getElem (inv.size ▸ ib)⟩
  have gone := inv.gone _ _ hr
  have v := ro.verdict b (List.mem_of_getElem? hb)
  unfold context.project_key_loop5.body
  simp only [inC, ite_true, known hr, bind_ok]
  cases r with
  | true =>
    obtain ⟨q, _, par, joins⟩ := gone.mp rfl
    simp only [ite_true, next, bind_ok]
    refine ⟨_, rfl, .inl ⟨rfl, fun c e claim => ?_⟩⟩
    have hq := List.getElem?_eq_getElem (Nat.lt_trans (fo.lt par.1).1 (fo.lt par.1).2)
    have enc := (encloses_iff ro hq hb).mp par
    cases profile with
    | ScopedClaims =>
      exact claim.2.2.2.1 _ (e ▸ enc) (e ▸ (verdict_same ro hb hq).mp joins)
    | GrantShaped =>
      exact claim.2.2.2.2.2.2 _ (e ▸ enc) ((uniform_iff ro hq).mp joins)
  | false =>
    have stands : ∀ q, Parent (Above base) q i.val → ¬ Joins (wholeOnly profile) (Above base) (Verdict base) q i.val :=
      fun q par j => Bool.false_ne_true (gone.mpr ⟨q, Nat.zero_le _, par, j⟩)
    have count : cell.children.val.length ≤ base.length :=
      few nodup fun d m => (fo.lt ((kidMem d).mp m).below).2
    obtain ⟨hs, col, few_, holes⟩ := collected catalog cell.children cells removed nodup
      (fun d m => by
        have rest := (kidMem d).mp m
        have ld := (fo.lt rest.below).2
        obtain ⟨r, hr'⟩ : ∃ r, removed.val[d.val]? = some r := ⟨_, List.getElem?_eq_getElem (inv.size ▸ ld)⟩
        obtain ⟨x, hx, nx, _⟩ := inv.filled.get (List.getElem?_eq_getElem ld)
        refine ⟨?_, x, hx, nx ▸ (ro.start (List.getElem?_eq_getElem ld)).canonical ca canon⟩
        cases r with
        | false => exact hr'
        | true =>
          obtain ⟨q, _, par, j⟩ := (inv.gone _ _ hr').mp rfl
          exact (rest.stands fo par j).elim)
      (fun a _ d _ x y hx hy e => by
        obtain ⟨x', hx', nx, _⟩ := inv.filled.2 _ _ hx
        obtain ⟨y', hy', ny, _⟩ := inv.filled.2 _ _ hy
        exact UScalar.val_inj (ro.same hx' hy' (nx ▸ ny ▸ e)))
      (by omega)
    have among (n : name.Name) : (∃ d ∈ cell.children.val, ∃ c, cells.val[d.val]? = some c ∧ c.name = n) ↔
        ∃ (j : Nat) (x : context.Cell), base[j]? = some x ∧ x.name = n ∧ Rest (wholeOnly profile) (Above base) (Verdict base) i.val j := by
      constructor
      · rintro ⟨d, m, c, hc', rfl⟩
        obtain ⟨x, hx, nx, _⟩ := inv.filled.2 _ _ hc'
        exact ⟨d.val, x, hx, nx.symm, (kidMem d).mp m⟩
      · rintro ⟨j, x, hx, rfl, rest⟩
        have lj := (List.getElem?_eq_some_iff.mp hx).1
        obtain ⟨c, hc', nc, _⟩ := inv.filled.get hx
        exact ⟨⟨j, by omega⟩, (kidMem _).mpr rest, c, hc', nc⟩
    have holeCanon : ∀ t ∈ hs.val, Canonical (ScopeName t) := fun t m => by
      obtain ⟨n, h, tag⟩ := (holes.2 t).mp m
      obtain ⟨j, x, hx, rfl, _⟩ := (among n).mp h
      exact Tag.canonical ((ro.start hx).canonical ca canon) tag
    have holeRoom : 2 * (1 + 256 * hs.val.length) + 65540 < UScalarTy.Usize.size := by omega
    obtain ⟨live, probe, liveLaw⟩ := region_nonempty_exact entry b.name hs
      (fun p _ => canonical_ids cb p) (canonical_holes holeCanon) holeRoom
    simp only [Bool.false_eq_true, ite_false, known hc, alloc.vec.Vec.deref_eq, col, alloc.string.String.deref,
      alloc.string.String.as_str, found, nm, probe, bind_ok, kd]
    -- what a claim starting here would have to be
    have changes (hp : profile = .ScopedClaims) :
        Holes catalog (Turn rules key anchor b.name) hs.val ∧
          ∀ e, Encloses rules key anchor e b.name → ¬ Same rules key b.name e := by
      subst hp
      refine ⟨⟨holes.1, fun t => (holes.2 t).trans (exists_congr fun n => and_congr_left fun _ => (among n).trans ?_)⟩, ?_⟩
      · constructor
        · rintro ⟨j, x, hx, rfl, rest⟩; exact (turn_iff ro hb hx).mp rest
        · intro t
          obtain ⟨j, x, hx, rfl⟩ := at_start ro t.1
          exact ⟨j, x, hx, rfl, (turn_iff ro hb hx).mpr t⟩
      · intro e enc same
        obtain ⟨j, x, hx, rfl⟩ := at_start ro enc.1
        exact stands j ((encloses_iff ro hx hb).mpr enc) ((verdict_same ro hb hx).mpr same)
    have whole (hp : profile = .GrantShaped) :
        (hs.val = [] ↔ Uniform rules key anchor b.name) ∧
          ∀ e, Encloses rules key anchor e b.name → ¬ Uniform rules key anchor e := by
      subst hp
      constructor
      · rw [← uniform_iff ro hb]
        constructor
        · rintro none ⟨d, up, ne⟩
          obtain ⟨c, par, _⟩ := fo.toward up
          have hc' := List.getElem?_eq_getElem (fo.lt par.1).2
          obtain ⟨t, _, tag⟩ := scope_kind_exact catalog (base[c]'(fo.lt par.1).2).name
          have := (holes.2 t).mpr ⟨_, (among _).mpr ⟨c, _, hc', rfl, ⟨d, up, ne⟩, par⟩, tag⟩
          rw [none] at this; cases this
        · intro pure_
          refine List.eq_nil_iff_forall_not_mem.mpr fun t m => ?_
          obtain ⟨n, h, _⟩ := (holes.2 t).mp m
          obtain ⟨j, x, hx, _, rest⟩ := (among n).mp h
          exact pure_ rest.1
      · intro e enc all
        obtain ⟨j, x, hx, rfl⟩ := at_start ro enc.1
        exact stands j ((encloses_iff ro hx hb).mpr enc) ((uniform_iff ro hx).mpr all)
    cases live with
    | false =>
      simp only [Bool.false_eq_true, ite_false, next, bind_ok]
      refine ⟨_, rfl, .inl ⟨rfl, fun ⟨k, n, hs'⟩ e claim => ?_⟩⟩
      dsimp only at e; subst e
      have dead : ¬ IntersectsKey entry b.name hs := fun h => Bool.false_ne_true (liveLaw.mpr h)
      cases profile with
      | ScopedClaims =>
        have : hs' = hs := Slice.val_inj (claim.2.2.2.2.unique (changes rfl).1)
        exact dead (this ▸ claim.2.2.1)
      | GrantShaped =>
        have : hs' = hs := Slice.val_inj (claim.2.2.2.2.1.trans ((whole rfl).1.mpr claim.2.2.2.2.2.1).symm)
        exact dead (this ▸ claim.2.2.1)
    | true =>
      have hits := liveLaw.mp rfl
      obtain ⟨gs, testP, lawP⟩ := profileTest profile .GrantShaped
      simp only [ite_true, testP, bind_ok, nameClone]
      have push := alloc.vec.Vec.push_of_lt out (b.kind, b.name, hs) size
      cases profile with
      | ScopedClaims =>
        have : gs = false := by cases gs with | false => rfl | true => exact absurd (lawP.mp rfl) nofun
        subst this
        simp only [Bool.false_eq_true, ite_false, push, bind_ok, next]
        exact ⟨_, rfl, .inr ⟨_, rfl, ⟨ro.start hb, v, hits, (changes rfl).2, (changes rfl).1⟩, rfl⟩⟩
      | GrantShaped =>
        have : gs = true := lawP.mpr rfl
        subst this
        obtain ⟨al, testA, lawA⟩ := kindTest b.kind .Allow
        obtain ⟨em, testE, lawE⟩ := emptyTest hs
        simp only [ite_true, testA, bind_ok]
        cases al with
        | false =>
          simp only [Bool.false_eq_true, ite_false, bind_ok, next]
          refine ⟨_, rfl, .inl ⟨rfl, fun ⟨k, n, hs'⟩ e claim => ?_⟩⟩
          dsimp only at e; subst e
          have : b.kind = k := v.unique claim.2.1
          exact Bool.false_ne_true (lawA.mpr (this.trans claim.2.2.2.1))
        | true =>
          simp only [ite_true, testE, bind_ok]
          cases em with
          | false =>
            simp only [Bool.false_eq_true, ite_false, bind_ok, next]
            refine ⟨_, rfl, .inl ⟨rfl, fun ⟨k, n, hs'⟩ e claim => ?_⟩⟩
            dsimp only at e; subst e
            exact Bool.false_ne_true (lawE.mpr ((whole rfl).1.mpr claim.2.2.2.2.2.1))
          | true =>
            simp only [ite_true, push, bind_ok, next]
            exact ⟨_, rfl, .inr ⟨_, rfl, ⟨ro.start hb, v, hits, lawA.mp rfl, lawE.mp rfl,
              (whole rfl).1.mp (lawE.mp rfl), (whole rfl).2⟩, rfl⟩⟩

private theorem listed (ro : Roster rules key anchor base) (ca : Canonical anchor)
    (canon : ∀ r ∈ rules, Canonical r.scope) (catalog : descriptor.Catalog) (entry : descriptor.Key)
    (found : descriptor.Catalog.key catalog key = .ok (some entry)) (profile : context.Profile)
    (cells : alloc.vec.Vec context.Cell) (removed : alloc.vec.Vec Bool)
    (inv : Merged (wholeOnly profile) base 0 cells.val removed.val)
    (room : 512 * base.length + 65600 < UScalarTy.Usize.size) :
    ∃ out, context.project_key_loop5 catalog key profile cells removed (alloc.vec.Vec.new Claim) ⟨0, by decide⟩ =
        .ok out ∧ out.val.length ≤ base.length ∧ out.val.Pairwise (Lt fun c => path c.2.1) ∧
      ∀ c, c ∈ out.val ↔ Claimed rules key anchor catalog entry profile c := by
  have walk : ⦃⌜True⌝⦄ context.project_key_loop5 catalog key profile cells removed (alloc.vec.Vec.new Claim) ⟨0, by decide⟩
      ⦃⇓ out => ⌜out.val.length ≤ base.length ∧ out.val.Pairwise (Lt fun c => path c.2.1) ∧
        ∀ c, c ∈ out.val ↔ Claimed rules key anchor catalog entry profile c⌝⦄ := by
    refine loop_total (σ := alloc.vec.Vec Claim × Std.Usize)
      (fun s => s.2.val ≤ base.length ∧ s.1.val.length ≤ s.2.val ∧ s.1.val.Pairwise (Lt fun c => path c.2.1) ∧
        ∀ c, c ∈ s.1.val ↔ Claimed rules key anchor catalog entry profile c ∧
          ∃ (j : Nat) (b : context.Cell), j < s.2.val ∧ base[j]? = some b ∧ c.2.1 = b.name)
      (fun s => base.length - s.2.val)
      (fun out : alloc.vec.Vec Claim => out.val.length ≤ base.length ∧ out.val.Pairwise (Lt fun c => path c.2.1) ∧
        ∀ c, c ∈ out.val ↔ Claimed rules key anchor catalog entry profile c) ?_
      (alloc.vec.Vec.new Claim, ⟨0, by decide⟩) ⟨Nat.zero_le _, by simp, by simp, by simp⟩ (by simp [LoopBound.steps]; omega)
    rintro ⟨out, i⟩ ⟨le, size, sorted, mem⟩
    dsimp only at le size sorted mem ⊢
    refine total_iff.mpr fun _ => ?_
    by_cases lt : i.val < base.length
    case neg =>
      have no : ¬ i < cells.len := fun h => lt (inv.filled.1 ▸ (inside _ _).mp h)
      unfold context.project_key_loop5.body
      simp only [no, ite_false]
      refine ⟨_, rfl, by omega, sorted, fun c => (mem c).trans ⟨(·.1), fun h => ⟨h, ?_⟩⟩⟩
      obtain ⟨j, b, hj, e⟩ := at_start ro h.1
      have := (List.getElem?_eq_some_iff.mp hj).1
      exact ⟨j, b, by omega, hj, e.symm⟩
    have hb := List.getElem?_eq_getElem lt
    generalize base[i.val] = b at hb
    obtain ⟨out', run, law⟩ := emitted ro ca canon catalog entry found profile cells removed inv room out (by omega) i b hb
    refine ⟨_, run, ⟨lt, ?_⟩, by show _ - (i.val + 1) < _; omega⟩
    show out'.val.length ≤ i.val + 1 ∧ out'.val.Pairwise _ ∧ ∀ c, c ∈ out'.val ↔ _ ∧
      ∃ (j : Nat) (b : context.Cell), j < i.val + 1 ∧ base[j]? = some b ∧ c.2.1 = b.name
    have grow (c : Claim) : (∃ (j : Nat) (x : context.Cell), j < i.val + 1 ∧ base[j]? = some x ∧ c.2.1 = x.name) ↔
        (∃ (j : Nat) (x : context.Cell), j < i.val ∧ base[j]? = some x ∧ c.2.1 = x.name) ∨ c.2.1 = b.name := by
      constructor
      · rintro ⟨j, x, l, hx, e⟩
        by_cases ji : j = i.val
        · subst ji; rw [hb] at hx; cases hx; exact .inr e
        · exact .inl ⟨j, x, by omega, hx, e⟩
      · rintro (⟨j, x, l, hx, e⟩ | e)
        · exact ⟨j, x, by omega, hx, e⟩
        · exact ⟨i.val, b, by omega, hb, e⟩
    rcases law with ⟨rfl, none⟩ | ⟨c, e, claim, rfl'⟩
    · refine ⟨by omega, sorted, fun c => ?_⟩
      rw [mem, grow]
      exact ⟨fun ⟨h, g⟩ => ⟨h, .inl g⟩, fun ⟨h, g⟩ => ⟨h, g.resolve_right fun e => none c e h⟩⟩
    · rw [rfl']
      refine ⟨by simp; omega, List.pairwise_append.mpr ⟨sorted, List.pairwise_singleton .., fun a m d n => ?_⟩, fun d => ?_⟩
      · obtain ⟨_, j, x, l, hx, ea⟩ := (mem a).mp m
        rw [List.mem_singleton.mp n]
        show Before (path a.2.1) (path c.2.1)
        rw [ea, e]; exact ro.order hx hb l
      · rw [List.mem_append, List.mem_singleton, mem, grow]
        constructor
        · rintro (⟨h, g⟩ | rfl)
          · exact ⟨h, .inl g⟩
          · exact ⟨claim, .inr e⟩
        · rintro ⟨h, g | g⟩
          · exact .inl ⟨h, g⟩
          · exact .inr (h.unique claim (g.trans e.symm))
  exact total walk trivial
end

/-- The key has more rule scopes below the anchor than the server is willing to list. -/
def OverBudget (rules : List policy.Rule) (key : Str) (anchor : name.Name) (budget : Option Std.Usize) : Prop :=
  ∃ (limit : Std.Usize) (scopes : List name.Name), budget = some limit ∧ scopes.Pairwise (Lt path) ∧ (∀ n, n ∈ scopes ↔ Cuts rules key anchor n) ∧
    limit.val < scopes.length

/-- **The claims of one key at one anchor are exactly those §3.6 describes**, in name order, and they are
    withheld exactly when the key has more rule scopes below the anchor than the budget allows. -/
theorem project_key_exact (catalog : descriptor.Catalog) (rules : Slice policy.Rule) (key : Str)
    (anchor : name.Name) (profile : context.Profile) (budget : Option Std.Usize) (entry : descriptor.Key)
    (found : descriptor.Catalog.key catalog key = .ok (some entry)) (ca : Canonical anchor)
    (canon : ∀ r ∈ rules.val, Canonical r.scope) (room : 512 * rules.val.length + 70000 < UScalarTy.Usize.size) :
    ∃ out withheld, context.project_key catalog rules key anchor profile budget = .ok (out, withheld) ∧
      (withheld = true ↔ OverBudget rules.val key anchor budget) ∧
      out.val.length ≤ rules.val.length + 1 ∧ out.val.Pairwise (Lt fun c => path c.2.1) ∧
      ∀ c, c ∈ out.val ↔ withheld = false ∧ Claimed rules.val key anchor catalog entry profile c := by
  obtain ⟨ds, runD, sortedD, memD, sizeD⟩ := descendants rules key anchor ca canon (by omega)
  have over : OverBudget rules.val key anchor budget ↔ ∃ limit, budget = some limit ∧ limit.val < ds.val.length := by
    constructor
    · rintro ⟨limit, scopes, e, s, m, l⟩
      have : scopes = ds.val := sorted_unique s sortedD fun n => (m n).trans (memD n).symm
      exact ⟨limit, e, this ▸ l⟩
    · rintro ⟨limit, e, l⟩; exact ⟨limit, ds.val, e, sortedD, memD, l⟩
  obtain ⟨start, startV, one⟩ := total (push_spec (alloc.vec.Vec.new name.Name) anchor) (by simp; omega)
  obtain ⟨ns, runN, sortedN, memN, sizeN⟩ := names ds anchor ca
    (fun n m => by obtain ⟨_, r, rm, _, rfl⟩ := (memD n).mp m; exact canon r rm) (by omega) start one
  obtain ⟨cells, runC, named, facts⟩ := classified rules key ns (by omega)
  have ro : Roster rules.val key anchor cells.val :=
    ⟨named ▸ sortedN, fun n => by rw [named, memN, memD]; rfl, fun c m => (facts c m).1⟩
  have len : cells.val.length ≤ rules.val.length + 1 := by
    have := congrArg List.length named; simp at this; omega
  obtain ⟨kids, runK, fill⟩ := adopted ro ca canon cells rfl (fun c m => (facts c m).2) (by omega)
  obtain ⟨flags, runF, fresh⟩ := unremoved kids (by rw [fill.1]; omega)
  obtain ⟨cells', flags', runM, inv⟩ := merged (whole := wholeOnly profile) (ro.forest ca canon) (by omega) profile
    (by cases profile <;> simp [wholeOnly]) kids flags fill fresh
  obtain ⟨out, runE, sizeE, sortedE, memE⟩ := listed ro ca canon catalog entry found profile cells' flags' inv (by omega)
  have six : @context.project_key_loop6 = @context.project_key_loop0 := rfl
  have seven : @context.project_key_loop7 = @context.project_key_loop1 := rfl
  have eight : @context.project_key_loop8 = @context.project_key_loop2 := rfl
  have nine : @context.project_key_loop9 = @context.project_key_loop3 := rfl
  have ten : @context.project_key_loop10 = @context.project_key_loop4 := rfl
  have eleven : @context.project_key_loop11 = @context.project_key_loop5 := rfl
  have good (no : ¬ OverBudget rules.val key anchor budget) :
      ((false : Bool) = true ↔ OverBudget rules.val key anchor budget) ∧
      out.val.length ≤ rules.val.length + 1 ∧ out.val.Pairwise (Lt fun c => path c.2.1) ∧
      ∀ c, c ∈ out.val ↔ (false : Bool) = false ∧ Claimed rules.val key anchor catalog entry profile c :=
    ⟨⟨nofun, fun h => (no h).elim⟩, by omega, sortedE, fun c => by simp [memE]⟩
  unfold context.project_key
  cases budget with
  | none =>
    simp only [runD, nameClone, bind_ok, startV, alloc.vec.Vec.deref_eq, core.slice.Slice.iter, runN, runC, runK, runF,
      runM, runE]
    exact ⟨out, false, rfl, good fun h => by obtain ⟨_, e, _⟩ := over.mp h; cases e⟩
  | some limit =>
    simp only [runD, bind_ok]
    by_cases big : ds.len > limit
    · simp only [big, ite_true]
      have o := over.mpr ⟨limit, rfl, (inside ds limit).mp big⟩
      exact ⟨_, true, rfl, ⟨fun _ => o, fun _ => rfl⟩, by simp, by simp, by simp⟩
    · simp only [big, ite_false, six, seven, eight, nine, ten, eleven, nameClone, bind_ok, startV,
        alloc.vec.Vec.deref_eq, core.slice.Slice.iter, runN, runC, runK, runF, runM, runE]
      refine ⟨out, false, rfl, good fun h => ?_⟩
      obtain ⟨_, e, l⟩ := over.mp h
      cases e
      exact big ((inside ds limit).mpr l)

#print axioms project_key_exact
end AuthzProof.ProjectionClaims
