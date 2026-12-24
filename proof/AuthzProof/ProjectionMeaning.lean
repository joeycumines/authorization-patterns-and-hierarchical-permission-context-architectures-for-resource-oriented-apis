module
public import AuthzProof.ProjectionClaims
public import AuthzProof.PolicyDecision

/-! §§1.4, 3.6. What the claims of one key say. A claim holds at every name in
    its region, existing or not, and an ALLOW or DENY is the decision enforcement
    makes there whatever the facts. Two claims never cover the same name. Scoped
    claims cover every name the key can target; grant-shaped claims cover every
    name beneath a scope that allows throughout. -/

@[expose] public section
open Aeneas.Bounded authz
set_option linter.deprecated.syntax false

namespace AuthzProof.ProjectionMeaning
open ContextWire ContextProjectionGeometry ContextLaws NameOrder ProjectionCells ProjectionClaims Hierarchy

/-- The names a claim is about. -/
def Region (c : Claim) (n : name.Name) : Prop := InOpen c.2.1 (c.2.2.val.map ScopeName) n

/-! ## Verdicts are enforcement decisions -/

theorem allow_enforced {rules : List policy.Rule} {key n} (v : CellVerdict rules key n .Allow)
    (facts : policy.Facts) (errors : policy.ErrorPolicy) (subject revision : Str) :
    Decision.Allows rules key n facts errors subject revision := by
  obtain ⟨⟨r, m, match_, permit, plain, safe⟩, none⟩ := v
  exact ⟨⟨r, m, match_, permit, .inl safe, .inl ⟨plain, rfl⟩⟩, fun f mf block => none ⟨f, mf, block.1, block.2.1⟩⟩

theorem deny_enforced {rules : List policy.Rule} {key n} (v : CellVerdict rules key n .Deny)
    (facts : policy.Facts) (errors : policy.ErrorPolicy) (subject revision : Str) :
    ¬ Decision.Allows rules key n facts errors subject revision := by
  rintro ⟨⟨p, mp, matched, permit, _⟩, open_⟩
  rcases v with ⟨r, m, match_, forbid, ⟨plain, safe⟩, _⟩ | none
  · refine open_ r m ⟨match_, forbid, fun off => ?_, fun failed => ?_⟩
    · rcases off.2 with ⟨_, e⟩ | ⟨_, some_, _⟩
      · cases e
      · rw [plain] at some_; cases some_
    · have risky := failed.2.1; rw [safe] at risky; cases risky
  · exact none ⟨p, mp, matched, permit⟩

section
variable {rules : List policy.Rule} {key : Str} {anchor : name.Name}

theorem Same.refl (a : name.Name) : Same rules key a a := fun _ => Iff.rfl
theorem Same.symm {a b : name.Name} (h : Same rules key a b) : Same rules key b a := fun k => (h k).symm
theorem Same.trans {a b c : name.Name} (h : Same rules key a b) (g : Same rules key b c) : Same rules key a c :=
  fun k => (h k).trans (g k)

/-- Between an allowed name and an allowed name beneath it, everything is allowed. -/
theorem allow_between {f m n : name.Name} (above : CellVerdict rules key f .Allow) (fm : Covers f m) (mn : Covers m n)
    (below : CellVerdict rules key n .Allow) : CellVerdict rules key m .Allow := by
  obtain ⟨⟨r, mr, ⟨over, has⟩, sure⟩, _⟩ := above
  exact ⟨⟨r, mr, ⟨cover_trans over fm, has⟩, sure⟩, fun ⟨x, mx, ⟨over, has⟩, forbid⟩ => below.2 ⟨x, mx, ⟨cover_trans over mn, has⟩, forbid⟩⟩

theorem allow_same {a b : name.Name} (ha : CellVerdict rules key a .Allow) (hb : CellVerdict rules key b .Allow) : Same rules key a b :=
  fun _ => ⟨fun h => h.unique ha ▸ hb, fun h => h.unique hb ▸ ha⟩

/-- Among starts satisfying `P`, one is deepest. -/
private theorem deepest {P : name.Name → Prop} (n : name.Name) (within : ∀ s, P s → Covers s n)
    (some_ : ∃ s, P s) : ∃ s, P s ∧ ∀ r, P r → r.segments.val.length ≤ s.segments.val.length := by
  classical
  apply Classical.byContradiction
  intro no
  have climb : ∀ k : Nat, ∃ s, P s ∧ k ≤ s.segments.val.length := by
    intro k
    induction k with
    | zero => obtain ⟨s, h⟩ := some_; exact ⟨s, h, Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨s, h, l⟩ := ih
      apply Classical.byContradiction
      intro stuck
      exact no ⟨s, h, fun r hr => Classical.byContradiction fun g => stuck ⟨r, hr, by omega⟩⟩
  obtain ⟨s, h, l⟩ := climb (n.segments.val.length + 1)
  have := (within s h).length_le; omega

/-- Among starts satisfying `P`, one is highest. -/
private theorem highest {P : name.Name → Prop} (some_ : ∃ s, P s) :
    ∃ s, P s ∧ ∀ r, P r → s.segments.val.length ≤ r.segments.val.length := by
  classical
  have h : ∃ k, ∃ s, P s ∧ s.segments.val.length = k := by obtain ⟨s, h⟩ := some_; exact ⟨_, s, h, rfl⟩
  obtain ⟨s, hs, e⟩ := Nat.find_spec h
  exact ⟨s, hs, fun r hr => by rw [e]; exact Nat.find_min' h ⟨r, hr, rfl⟩⟩

variable (ca : Canonical anchor) (canon : ∀ r ∈ rules, Canonical r.scope)
include ca canon

private theorem above_or {a b n : name.Name} (ha : Starts rules key anchor a) (hb : Starts rules key anchor b)
    (an : Covers a n) (bn : Covers b n) : a = b ∨ StrictBelow a b ∨ StrictBelow b a := by
  have ka := ha.canonical ca canon
  have kb := hb.canonical ca canon
  by_cases e : a.path = b.path
  · exact .inl (name_inj ka kb (congrArg (·.bytes.val) e))
  · rcases cover_linear an bn with h | h
    · exact .inr (.inl ((strict_iff ka kb).mpr ⟨e, h⟩))
    · exact .inr (.inr ((strict_iff kb ka).mpr ⟨Ne.symm e, h⟩))

/-- Every name under the anchor belongs to the deepest start covering it, whose verdict it has. -/
private theorem owner {n : name.Name} (under : Covers anchor n) :
    ∃ s, Starts rules key anchor s ∧ Covers s n ∧ Same rules key s n ∧
      ∀ r, Starts rules key anchor r → Covers r n → r = s ∨ StrictBelow r s := by
  obtain ⟨s, ⟨hs, cs⟩, deep⟩ := deepest (P := fun s => Starts rules key anchor s ∧ Covers s n) n (fun _ h => h.2)
    ⟨anchor, .inl rfl, under⟩
  have far : ∀ r, Starts rules key anchor r → Covers r n → r = s ∨ StrictBelow r s := fun r hr cr => by
    rcases above_or ca canon hr hs cr cs with e | e | e
    · exact .inl e
    · exact .inr e
    · have := deep r ⟨hr, cr⟩; have := e.2; omega
  refine ⟨s, hs, cs, fun k => InCell.verdict (anchor := anchor) ⟨?_, cs, fun r cut below cr => ?_⟩, far⟩
  · rcases hs with rfl | cut
    · exact List.prefix_rfl
    · exact cut.1.1
  · rcases far r (.inr cut) cr with e | e
    · subst e; exact Nat.lt_irrefl _ below.2
    · have := below.2; have := e.2; omega

omit ca canon in
/-- A start below `s` with another verdict has the nearest such start above it, or is one. -/
private theorem turning {s d : name.Name} (hd : Starts rules key anchor d)
    (below : StrictBelow s d) (ne : ¬ Same rules key d s) : ∃ h, Turn rules key anchor s h ∧ Covers h d := by
  obtain ⟨h, ⟨st, up, cov, differs⟩, first⟩ := highest
    (P := fun h => Starts rules key anchor h ∧ StrictBelow s h ∧ Covers h d ∧ ¬ Same rules key h s)
    ⟨d, hd, below, List.prefix_rfl, ne⟩
  refine ⟨h, ⟨st, up, differs, fun r hr sr rh => Classical.byContradiction fun no => ?_⟩, cov⟩
  have := first r ⟨hr, sr, cover_trans rh.1 cov, no⟩
  have := rh.2; omega

omit ca canon in
private theorem hole {catalog} {among : name.Name → Prop} {hs : List context.Scope} (holes : Holes catalog among hs)
    {h n : name.Name} (m : among h) (cov : Covers h n) : ∃ x ∈ hs.map ScopeName, Covers x n := by
  obtain ⟨t, _, tag⟩ := scope_kind_exact catalog h
  refine ⟨ScopeName t, List.mem_map.mpr ⟨t, (holes.2 t).mpr ⟨h, m, tag⟩, rfl⟩, ?_⟩
  cases t with
  | Root => exact List.nil_prefix
  | Resource x | Collection x => exact (show x = h from tag.1) ▸ cov

variable {catalog : descriptor.Catalog} {entry : descriptor.Key} {profile : context.Profile}

/-- **A claim holds at every name of its region.** -/
theorem claim_true {c : Claim} (claim : Claimed rules key anchor catalog entry profile c) {n : name.Name}
    (within : Region c n) : CellVerdict rules key n c.1 := by
  obtain ⟨start, verdict, _, rest⟩ := claim
  have under : Covers anchor n := by
    rcases start with e | cut
    · exact e ▸ within.1
    · exact cover_trans cut.1.1 within.1
  obtain ⟨d, hd, cd, same, far⟩ := owner ca canon under
  suffices h : Same rules key d c.2.1 from (same _).mp ((h _).mpr verdict)
  rcases far _ start within.1 with e | below
  · exact e ▸ Same.refl _
  · apply Classical.byContradiction
    intro ne
    cases profile with
    | GrantShaped => exact ne (rest.2.2.1 d hd below)
    | ScopedClaims =>
      obtain ⟨h, turn, cov⟩ := turning hd below ne
      obtain ⟨x, m, cx⟩ := hole rest.2 turn (cover_trans cov cd)
      exact within.2 x m cx

/-- The nearest start above a start that is not the anchor. -/
private theorem enclosing {s : name.Name} (hs : Starts rules key anchor s) (ne : s ≠ anchor) :
    ∃ e, Encloses rules key anchor e s := by
  have up : StrictBelow anchor s := hs.elim (absurd · ne) (·.1)
  obtain ⟨e, ⟨he, be⟩, deep⟩ := deepest (P := fun e => Starts rules key anchor e ∧ StrictBelow e s) s
    (fun _ h => h.2.1) ⟨anchor, .inl rfl, up⟩
  refine ⟨e, he, be, fun r hr br => ?_⟩
  rcases above_or ca canon hr he br.1 be.1 with h | h | h
  · exact .inl h
  · exact .inr h
  · have := deep r ⟨hr, br⟩; have := h.2; omega

/-- **Two claims of a key never cover the same name.** -/
theorem claims_apart {a b : Claim} (ha : Claimed rules key anchor catalog entry profile a)
    (hb : Claimed rules key anchor catalog entry profile b) {n : name.Name} (na : Region a n) (nb : Region b n) :
    a = b := by
  have no {a b : Claim} (ha : Claimed rules key anchor catalog entry profile a)
      (hb : Claimed rules key anchor catalog entry profile b) (na : Region a n) (nb : Region b n)
      (below : StrictBelow a.2.1 b.2.1) : False := by
    have ne : b.2.1 ≠ anchor := fun e => by
      rcases ha.1 with h | cut
      · rw [h, e] at below; exact Nat.lt_irrefl _ below.2
      · have := cut.1.2; have := below.2; rw [e] at this; omega
    obtain ⟨e, enc⟩ := enclosing ca canon hb.1 ne
    have same : Same rules key b.2.1 a.2.1 := fun k => by
      have va := claim_true ca canon ha na
      have vb := claim_true ca canon hb nb
      have kinds := va.unique vb
      exact ⟨fun h => h.unique hb.2.1 ▸ kinds ▸ ha.2.1, fun h => h.unique ha.2.1 ▸ kinds.symm ▸ hb.2.1⟩
    have reach := enc.2.2 _ ha.1 below
    cases profile with
    | GrantShaped =>
      refine hb.2.2.2.2.2.2 e enc fun r hr er => ?_
      have uni := ha.2.2.2.2.2.1
      have eq : Same rules key e a.2.1 := by
        rcases reach with h | h
        · exact h ▸ Same.refl _
        · exact uni e enc.1 h
      have ar : StrictBelow a.2.1 r := reach.elim (· ▸ er) (strict_trans · er)
      exact Same.trans (uni r hr ar) (Same.symm eq)
    | ScopedClaims =>
      have differs := hb.2.2.2.1 e enc
      rcases reach with h | h
      · exact differs (h ▸ same)
      · obtain ⟨x, turn, cov⟩ := turning enc.1 h fun g => differs (Same.trans same (Same.symm g))
        obtain ⟨y, m, cy⟩ := hole ha.2.2.2.2 turn (cover_trans cov (cover_trans enc.2.1.1 nb.1))
        exact na.2 y m cy
  rcases above_or ca canon ha.1 hb.1 na.1 nb.1 with h | h | h
  · exact ha.unique hb h
  · exact (no ha hb na nb h).elim
  · exact (no hb ha nb na h).elim

end

/-! ## Nothing is missed -/

theorem compare_exists (a b : Bytes) : ∃ k, KeyCompare a b k := by
  induction a generalizing b with
  | nil => cases b with
    | nil => exact ⟨_, .empty⟩
    | cons => exact ⟨_, .shortLeft⟩
  | cons x xs ih => cases b with
    | nil => exact ⟨_, .shortRight⟩
    | cons y ys =>
      rcases Nat.lt_trichotomy (rank x) (rank y) with h | h | h
      · exact ⟨_, .less h⟩
      · cases rank_inj h; obtain ⟨k, hk⟩ := ih ys; exact ⟨k, .equalHead hk⟩
      · exact ⟨_, .greater h⟩

/-- A sorted list has room for one entry more. -/
private theorem placed {α : Type} (f : α → Bytes) (xs : List α) (x : α) (sorted : xs.Pairwise (Lt f))
    (fresh : ∀ a ∈ xs, f a ≠ f x) : ∃ ys : List α, ys.Pairwise (Lt f) ∧ ∀ a, a ∈ ys ↔ a ∈ xs ∨ a = x := by
  induction xs with
  | nil => exact ⟨[x], by simp, by simp⟩
  | cons b xs ih =>
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp sorted
    obtain ⟨k, cmp⟩ := compare_exists (f b) (f x)
    cases k with
    | eq => exact absurd (compare_eq cmp rfl) (fresh b List.mem_cons_self)
    | lt =>
      obtain ⟨ys, sy, my⟩ := ih rest fun a m => fresh a (List.mem_cons_of_mem _ m)
      refine ⟨b :: ys, List.pairwise_cons.mpr ⟨fun a m => ?_, sy⟩, fun a => by simp [my, or_assoc]⟩
      rcases (my a).mp m with m | rfl
      · exact first a m
      · exact cmp
    | gt =>
      have lt : Lt f x b := compare_swap cmp rfl
      refine ⟨x :: b :: xs, List.pairwise_cons.mpr ⟨fun a m => ?_, sorted⟩, fun a => by simp [or_comm]⟩
      rcases List.mem_cons.mp m with rfl | m
      · exact lt
      · exact before_trans lt (first a m)

/-- Finitely many canonical names have a hole list. -/
theorem holes_exist (catalog : descriptor.Catalog) (among : name.Name → Prop) (l : List name.Name)
    (all : ∀ n, among n → n ∈ l) (canon : ∀ n, among n → Canonical n) :
    ∃ hs, Holes catalog among hs ∧ hs.length ≤ l.length := by
  classical
  induction l generalizing among with
  | nil => exact ⟨[], ⟨.nil, fun t => ⟨nofun, fun ⟨n, h, _⟩ => absurd (all n h) List.not_mem_nil⟩⟩, Nat.le_refl _⟩
  | cons x l ih =>
    obtain ⟨hs, ⟨sorted, mem⟩, size⟩ := ih (fun n => among n ∧ n ≠ x)
      (fun n h => (List.mem_cons.mp (all n h.1)).resolve_left h.2) (fun n h => canon n h.1)
    by_cases yes : among x
    case neg =>
      refine ⟨hs, ⟨sorted, fun t => (mem t).trans (exists_congr fun n => and_congr_left fun _ => ?_)⟩, by simp; omega⟩
      exact ⟨(·.1), fun h => ⟨h, fun e => yes (e ▸ h)⟩⟩
    obtain ⟨t, _, tag⟩ := scope_kind_exact catalog x
    have cx := canon x yes
    have fresh : ∀ h ∈ hs, holeKey h ≠ holeKey t := fun h m e => by
      obtain ⟨n, ⟨an, ne⟩, tn⟩ := (mem h).mp m
      exact ne (name_inj (canon n an) cx ((Tag.key (canon n an) tn).symm.trans (e.trans (Tag.key cx tag))))
    obtain ⟨ys, sy, my⟩ := placed holeKey hs t sorted fresh
    refine ⟨ys, ⟨sy, fun u => ?_⟩, ?_⟩
    · rw [my, mem]
      constructor
      · rintro (⟨n, h, tn⟩ | rfl)
        · exact ⟨n, h.1, tn⟩
        · exact ⟨x, yes, tag⟩
      · rintro ⟨n, h, tn⟩
        by_cases e : n = x
        · subst e; exact .inr (Tag.unique tn tag)
        · exact .inl ⟨n, ⟨h, e⟩, tn⟩
    · have sub : ys ⊆ t :: hs := fun a m => ((my a).mp m).elim (List.mem_cons_of_mem _) (· ▸ List.mem_cons_self)
      have := ((Sorted.nodup sy).subperm sub).length_le
      simp at this ⊢; omega

/-- The key can be used at this name. -/
def Targets (entry : descriptor.Key) (n : name.Name) : Prop :=
  ∃ p ∈ entry.patterns.val, Realizes p (Region.namePath n)

theorem path_prefix {a b : name.Name} : Region.namePath a <+: Region.namePath b ↔ Covers a b := by
  refine ⟨fun h => ?_, fun h => h.map _⟩
  have e : ∀ (xs ys : List Str), xs.map NameFields.octets <+: ys.map NameFields.octets → xs <+: ys := by
    intro xs
    induction xs with
    | nil => intro _ _; exact List.nil_prefix
    | cons x xs ih =>
      intro ys h
      cases ys with
      | nil => exact absurd h.length_le (by simp)
      | cons y ys =>
        obtain ⟨hd, tl⟩ := List.cons_prefix_cons.mp h
        rw [text_inj hd]; exact List.cons_prefix_cons.mpr ⟨rfl, ih ys tl⟩
  exact e _ _ h

theorem path_bounded {n : name.Name} (cn : Canonical n) : BoundedPath (Region.namePath n) := by
  have bytes : ∀ xs : List Str, PathBytes (xs.map NameFields.octets) = (spelling xs).length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [spelling_cons]
      cases xs with
      | nil => simp [PathBytes, NameFields.octets]
      | cons y ys =>
        rw [List.length_append, ite_eq_right (by simp), List.length_cons, ← ih]
        simp [PathBytes, NameFields.octets]; omega
  obtain ⟨size, _, depth, _⟩ := NameBytes.limits cn
  refine ⟨by simpa [Region.namePath] using depth, ?_⟩
  rw [Region.namePath, bytes, ← show path n = _ from represented cn]; exact size

/-- A region with a name the key can target is not empty. -/
theorem live {entry : descriptor.Key} {n : name.Name} (cn : Canonical n) (target : Targets entry n) {k s}
    {hs : alloc.vec.Vec context.Scope} (within : Region (k, s, hs) n) : IntersectsKey entry s hs := by
  obtain ⟨p, m, real⟩ := target
  exact ⟨p, m, _, real, path_prefix.mpr within.1, path_bounded cn, fun h mh => mt path_prefix.mp (within.2 h mh)⟩

section
variable {rules : Slice policy.Rule} {key : Str} {anchor : name.Name} (ca : Canonical anchor)
  (canon : ∀ r ∈ rules.val, Canonical r.scope) {catalog : descriptor.Catalog} {entry : descriptor.Key}
include ca canon

/-- **Scoped claims cover every name the key can target.** -/
theorem scoped_covers (room : rules.val.length + 1 < UScalarTy.Usize.size) {n : name.Name} (cn : Canonical n)
    (under : Covers anchor n) (target : Targets entry n) :
    ∃ c, Claimed rules.val key anchor catalog entry .ScopedClaims c ∧ Region c n := by
  obtain ⟨d, hd, cd, _, far⟩ := owner ca canon under
  obtain ⟨t, ⟨ht, td, chain⟩, high⟩ := highest (P := fun t => Starts rules.val key anchor t ∧ (t = d ∨ StrictBelow t d) ∧
      ∀ r, Starts rules.val key anchor r → (t = r ∨ StrictBelow t r) → (r = d ∨ StrictBelow r d) → Same rules.val key r d)
    ⟨d, hd, .inl rfl, fun r _ h g => by
      rcases h with rfl | h
      · exact Same.refl _
      · rcases g with rfl | g
        · exact Same.refl _
        · exact (Nat.lt_irrefl _ (strict_trans h g).2).elim⟩
  have tn : Covers t n := cover_trans (td.elim (· ▸ List.prefix_rfl) (·.1)) cd
  obtain ⟨k, _, verdict⟩ := cell_kind_exact rules key t
  obtain ⟨hs, holes, size⟩ := holes_exist catalog (Turn rules.val key anchor t) (anchor :: rules.val.map (·.scope))
    (fun m h => by
      rcases h.1 with rfl | ⟨_, r, mr, _, rfl⟩
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r, mr, rfl⟩))
    (fun m h => h.1.canonical ca canon)
  have within : Region (k, t, ⟨hs, by simp at size; omega⟩) n := by
    refine ⟨tn, fun x mx cx => ?_⟩
    obtain ⟨u, mu, rfl⟩ := List.mem_map.mp mx
    obtain ⟨h, turn, tag⟩ := (holes.2 u).mp mu
    have ch : Covers h n := by
      cases u with
      | Root => show h.segments.val <+: _; rw [show h.segments.val = [] from tag]; exact List.nil_prefix
      | Resource y | Collection y => exact (show y = h from tag.1) ▸ cx
    have a := chain h turn.1 (.inr turn.2.1) (far h turn.1 ch)
    have b := chain t ht (.inl rfl) td
    exact turn.2.2.1 (Same.trans a (Same.symm b))
  refine ⟨_, ⟨ht, verdict, live cn target within, fun e enc same => ?_, holes⟩, within⟩
  have up : StrictBelow e t := enc.2.1
  have : Starts rules.val key anchor e ∧ (e = d ∨ StrictBelow e d) ∧
      ∀ r, Starts rules.val key anchor r → (e = r ∨ StrictBelow e r) → (r = d ∨ StrictBelow r d) → Same rules.val key r d := by
    refine ⟨enc.1, .inr (td.elim (· ▸ up) (strict_trans up)), fun r hr er rd => ?_⟩
    rcases er with rfl | er
    · exact Same.trans (Same.symm same) (chain t ht (.inl rfl) td)
    · have rn : Covers r n := cover_trans (rd.elim (· ▸ List.prefix_rfl) (·.1)) cd
      refine chain r hr ?_ rd
      rcases above_or ca canon ht hr tn rn with h | h | h
      · exact .inl h
      · exact .inr h
      · rcases enc.2.2 r hr h with g | g
        · exact (Nat.lt_irrefl _ (g ▸ er).2).elim
        · exact (Nat.lt_irrefl _ (strict_trans er g).2).elim
  have := high e this
  have := up.2; omega

/-- **Grant-shaped claims cover every name beneath a scope that allows throughout.** -/
theorem grants_cover {s n : name.Name} (cn : Canonical n) (hs : Starts rules.val key anchor s) (sn : Covers s n)
    (throughout : ∀ m, Canonical m → Covers s m → CellVerdict rules.val key m .Allow) (target : Targets entry n) :
    ∃ c, Claimed rules.val key anchor catalog entry .GrantShaped c ∧ Region c n := by
  have allow (r : name.Name) (hr : Starts rules.val key anchor r) (cov : Covers s r) :
      CellVerdict rules.val key r .Allow := throughout r (hr.canonical ca canon) cov
  have agree {a b : name.Name} (ha : CellVerdict rules.val key a .Allow) (hb : CellVerdict rules.val key b .Allow) :
      Same rules.val key a b := fun k => ⟨fun h => h.unique ha ▸ hb, fun h => h.unique hb ▸ ha⟩
  have here := allow s hs List.prefix_rfl
  obtain ⟨t, ⟨ht, tn, uni, va⟩, high⟩ := highest (P := fun t => Starts rules.val key anchor t ∧ Covers t n ∧
      Uniform rules.val key anchor t ∧ CellVerdict rules.val key t .Allow)
    ⟨s, hs, sn, fun r hr sr => agree (allow r hr sr.1) here, here⟩
  have within : Region (.Allow, t, alloc.vec.Vec.new _) n := ⟨tn, by simp⟩
  refine ⟨_, ⟨ht, va, live cn target within, rfl, rfl, uni, fun e enc all => ?_⟩, within⟩
  have := high e ⟨enc.1, cover_trans enc.2.1.1 tn, all, ((all t ht enc.2.1) _).mp va⟩
  have : e.segments.val.length < t.segments.val.length := enc.2.1.2
  omega

/-- **An allowed place is under one ALLOW.** Where the rules allow a place and some name the key can target beneath it, an
    answer lists an ALLOW from at or above the place, and no hole of it is over an allowed name. A Grant-Shaped answer
    does so once a scope over the place is allowed throughout. -/
theorem place_told (room : rules.val.length + 1 < UScalarTy.Usize.size) {place n : name.Name} (over : Covers anchor place)
    (here : CellVerdict rules.val key place .Allow) (cn : Canonical n) (under : Covers place n) (target : Targets entry n)
    (allowed : CellVerdict rules.val key n .Allow)
    (whole : profile = .GrantShaped → ∃ s, Starts rules.val key anchor s ∧ Covers s place ∧
      ∀ m, Canonical m → Covers s m → CellVerdict rules.val key m .Allow) :
    ∃ c, Claimed rules.val key anchor catalog entry profile c ∧ c.1 = .Allow ∧ Covers c.2.1 place ∧
      ∀ h ∈ c.2.2.val, ∀ m, Covers (ScopeName h) m → ¬ CellVerdict rules.val key m .Allow := by
  cases profile with
  | GrantShaped =>
    obtain ⟨s, hs, sp, throughout⟩ := whole rfl
    obtain ⟨c, claimed, within⟩ := grants_cover (catalog := catalog) ca canon cn hs (cover_trans sp under) throughout target
    refine ⟨c, claimed, claimed.2.2.2.1, ?_, fun h m => by rw [claimed.2.2.2.2.1] at m; cases m⟩
    rcases above_or ca canon hs claimed.1 (cover_trans sp under) within.1 with e | below | above
    · exact e ▸ sp
    · have ne : c.2.1 ≠ anchor := fun e => by
        have := below.2; rw [e] at this
        have := (hs.elim (· ▸ List.prefix_rfl) (·.1.1) : Covers anchor s).length_le; omega
      obtain ⟨e, enc⟩ := enclosing ca canon claimed.1 ne
      have se : Covers s e := (enc.2.2 s hs below).elim (· ▸ List.prefix_rfl) (·.1)
      refine (claimed.2.2.2.2.2.2 e enc fun r hr er => ?_).elim
      exact allow_same (throughout r (hr.canonical ca canon) (cover_trans se er.1)) (throughout e (enc.1.canonical ca canon) se)
    · exact cover_trans above.1 sp
  | ScopedClaims =>
    obtain ⟨c, claimed, within⟩ := scoped_covers (catalog := catalog) ca canon room cn (cover_trans over under) target
    have kind : c.1 = .Allow := (claim_true ca canon claimed within).unique allowed
    have start : CellVerdict rules.val key c.2.1 .Allow := kind ▸ claimed.2.1
    obtain ⟨d, hd, dp, same, _⟩ := owner ca canon over
    have top : CellVerdict rules.val key d .Allow := (same _).mpr here
    refine ⟨c, claimed, kind, ?_, fun h mh m hm yes => ?_⟩
    · rcases above_or ca canon hd claimed.1 (cover_trans dp under) within.1 with e | below | above
      · exact e ▸ dp
      · have ne : c.2.1 ≠ anchor := fun e => by
          have := below.2; rw [e] at this
          have := (hd.elim (· ▸ List.prefix_rfl) (·.1.1) : Covers anchor d).length_le; omega
        obtain ⟨e, enc⟩ := enclosing ca canon claimed.1 ne
        have de : Covers d e := (enc.2.2 d hd below).elim (· ▸ List.prefix_rfl) (·.1)
        exact (claimed.2.2.2.1 e enc (allow_same start (allow_between top de (cover_trans enc.2.1.1 within.1) allowed))).elim
      · exact cover_trans above.1 dp
    · obtain ⟨t, turn, tag⟩ := (claimed.2.2.2.2.2 h).mp mh
      have named : Covers t m := by
        cases h with
        | Root => show t.segments.val <+: _; rw [show t.segments.val = [] from tag]; exact List.nil_prefix
        | Resource y | Collection y => exact (show y = t from tag.1) ▸ hm
      exact turn.2.2.1 (allow_same (allow_between start turn.2.1.1 named yes) start)
end

#print axioms claim_true
#print axioms claims_apart
#print axioms scoped_covers
#print axioms grants_cover
#print axioms place_told
#print axioms allow_enforced
#print axioms deny_enforced
end AuthzProof.ProjectionMeaning
