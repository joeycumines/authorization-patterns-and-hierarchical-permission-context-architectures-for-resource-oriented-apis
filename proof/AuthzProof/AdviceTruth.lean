module
public import AuthzProof.AdviceChecks
public import AuthzProof.ClientTruth

/-! §§1.1, 4.4. **What the client tells the user is what the server decides.**
    For any finite run of client calls on replies the server gave, an ALLOW is the
    verdict of the server's own rules at the snapshot it names, for every name the
    call's targets stand for, whatever the facts; a DENY is a target those rules refuse. -/

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
set_option linter.deprecated.syntax false

namespace AuthzProof.AdviceTruth
open Advice ClientTruth Hierarchy ClientExpand Gives ContextLaws
open PlanNames (leading)

/-! ## The names a wildcard stands for -/

/-- A canonical name this pattern matches. -/
def Stands (q : domain.Pattern) (n : name.Name) : Prop := Canonical n ∧ Realizes q (Region.namePath n)

/-- A key pattern narrowed to a wildcard target matches exactly the target's names. -/
theorem narrow_same {p q r : domain.Pattern} (h : Narrows p q r) (x : Path) : Realizes r x ↔ Realizes q x := by
  obtain ⟨pq, rp, each⟩ := h
  unfold Realizes
  have at_ (i : Nat) (hr : i < r.atoms.val.length) (hq : i < q.atoms.val.length) (bs) :
      Describes (r.atoms.val[i]) bs ↔ Describes (q.atoms.val[i]) bs := by
    obtain ⟨c, e, n⟩ := each i _ _ (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem hq)
    rw [List.getElem?_eq_getElem hr] at e
    cases e
    generalize p.atoms.val[i]'(by omega) = a at n
    generalize r.atoms.val[i] = c at n
    generalize q.atoms.val[i] = b at n
    cases n <;> exact Iff.rfl
  constructor
  · rintro ⟨len, all⟩
    exact ⟨by omega, fun i hi hj => (at_ i (by omega) hi _).mp (all i (by omega) hj)⟩
  · rintro ⟨len, all⟩
    exact ⟨by omega, fun i hi hj => (at_ i hi (by omega) _).mpr (all i (by omega) hj)⟩

theorem leading_prefix {atoms : List domain.Atom} {segs : List Str} (len : atoms.length = segs.length)
    (all : ∀ (i : Nat) (hi : i < atoms.length) (hj : i < segs.length), Describes atoms[i] (NameFields.octets segs[i])) :
    leading atoms <+: segs := by
  induction atoms generalizing segs with
  | nil => exact List.nil_prefix
  | cons a atoms ih =>
    cases segs with
    | nil => cases len
    | cons s segs =>
      cases a with
      | Id v => exact List.nil_prefix
      | Literal w =>
        have here : w.bytes.val = NameFields.octets s := all 0 (by simp) (by simp)
        have : w = s := by obtain ⟨w⟩ := w; obtain ⟨s⟩ := s; exact congrArg Str.mk (Slice.val_inj here)
        subst this
        refine List.prefix_cons_inj w |>.mpr (ih (by simpa using len) fun i hi hj => ?_)
        exact all (i + 1) (by simpa using hi) (by simpa using hj)

/-- Each leading literal is the atom at its place. -/
theorem leading_at {atoms : List domain.Atom} {i} (h : i < (leading atoms).length) : atoms[i]? = some (.Literal ((leading atoms)[i])) := by
  induction atoms generalizing i with
  | nil => simp [leading] at h
  | cons a atoms ih =>
    cases a with
    | Id _ => simp [leading] at h
    | Literal w =>
      cases i with
      | zero => rfl
      | succ i => simpa [leading] using ih (by simpa [leading] using h)

/-- Every name a pattern matches starts with the pattern's leading literals. -/
theorem leading_under {q : domain.Pattern} {n : name.Name} (h : Realizes q (Region.namePath n)) : leading q.atoms.val <+: n.segments.val := by
  obtain ⟨len, all⟩ := h
  refine leading_prefix (by simpa [Region.namePath] using len) fun i hi hj => ?_
  have := all i hi (by simpa [Region.namePath] using hj); simpa [Region.namePath] using this

/-- When the wildcard stands for some name, its deepest common name is spelled by its leading literals. -/
theorem fixed_leading {q fixed n} (h : Fixed q fixed) (stands : Stands q n) : fixed.segments.val <+: leading q.atoms.val := by
  have canon := stands.1
  have pre := leading_under stands.2
  rcases h with spelled | ⟨_, root, _⟩
  case inr => rw [root]; exact List.nil_prefix
  have size : (spelling (leading q.atoms.val)).length < UScalarTy.Usize.size := Nat.lt_of_le_of_lt spelled.1 (by decide)
  let m : name.Name := ⟨⟨⟨spelling (leading q.atoms.val), size⟩⟩, ⟨leading q.atoms.val, Nat.lt_of_le_of_lt pre.length_le n.segments.bound⟩⟩
  have cm : Canonical m := NameBytes.canonicalPrefix canon rfl pre
  have eq : m = fixed := (nameEqualityTrue cm (.inr ⟨_, spelled⟩)).mp (by
    rw [nameEquality, Result.ok.injEq, decide_eq_true_eq]
    have path : fixed.path.bytes.val = spelling (leading q.atoms.val) := spelled.2.2.2.2.2.1
    obtain ⟨⟨p⟩, segs⟩ := fixed
    exact congrArg Str.mk (Slice.val_inj path.symm))
  rw [← eq]

/-- The deepest name every match is under really covers each of them. -/
theorem fixed_covers {q fixed n} (h : Fixed q fixed) (stands : Stands q n) : Covers fixed n :=
  (fixed_leading h stands).trans (leading_under stands.2)

/-- **An ALLOW that spans a wildcard covers every name it stands for.** -/
theorem spans_all {ps cs : List domain.Pattern} {q fixed k} (some_ : cs ≠ []) (cands : ∀ c, c ∈ cs ↔ ∃ p ∈ ps, Narrows p q c) (at_ : Fixed q fixed)
    (spans : Spans cs fixed k) {n} (stands : Stands q n) : Region.InRegion k.region n := by
  refine ⟨List.IsPrefix.trans spans.1 (fixed_covers at_ stands), fun h m under => spans.2 h m ?_⟩
  obtain ⟨c, mc⟩ := List.exists_mem_of_ne_nil cs some_
  obtain ⟨p, _, narrow⟩ := (cands c).mp mc
  exact ⟨c, mc, _, (narrow_same narrow _).mpr stands.2, name_path_mono.mp under, ProjectionMeaning.path_bounded stands.1, by simp [Vec.new]⟩

/-! ## A verdict is the rules' own -/

/-- Some live reply of this snapshot token was computed from rules with `Φ`. -/
def Proves (world : World) (h : List client.Frame) (now : freshness.Timestamp) (maximum : context.Profile) (t : Str)
    (Φ : Basis → Prop) : Prop :=
  ∃ fr ∈ h, fr.stamp.token = t ∧ Live now maximum fr ∧ ∃ b, world fr.stamp b ∧ Φ b

/-- Some live reply of this era-scoped snapshot slot was computed from rules with `Φ`. -/
def ProvesSlot (world : World) (h : List client.Frame) (now : freshness.Timestamp) (maximum : context.Profile) (s : Std.U64)
    (Φ : Basis → Prop) : Prop :=
  ∃ fr ∈ h, fr.slot = s ∧ Live now maximum fr ∧ ∃ b, world fr.stamp b ∧ Φ b

theorem Proves.mono {world h now maximum t} {Φ Ψ : Basis → Prop} (p : Proves world h now maximum t Φ) (imp : ∀ r, Φ r → Ψ r) :
    Proves world h now maximum t Ψ := by
  obtain ⟨fr, m, tok, live, rules, at_, law⟩ := p
  exact ⟨fr, m, tok, live, rules, at_, imp rules law⟩

theorem ProvesSlot.mono {world h now maximum s} {Φ Ψ : Basis → Prop} (p : ProvesSlot world h now maximum s Φ) (imp : ∀ r, Φ r → Ψ r) :
    ProvesSlot world h now maximum s Ψ := by
  obtain ⟨fr, m, slot, live, rules, at_, law⟩ := p
  exact ⟨fr, m, slot, live, rules, at_, imp rules law⟩

theorem ProvesSlot.toProves {world h now maximum s} {Φ : Basis → Prop} (p : ProvesSlot world h now maximum s Φ) :
    ∃ t, Proves world h now maximum t Φ := by
  obtain ⟨fr, m, _, live, rules, at_, law⟩ := p
  exact ⟨fr.stamp.token, fr, m, rfl, live, rules, at_, law⟩

theorem says_true {world h now maximum s f key k} (honest : ∀ fr ∈ h, Honest world fr) (said : Says (Live now maximum) h s f key k) :
    ProvesSlot world h now maximum s fun b => (∀ n, Region.InRegion k.region n → CellVerdict b.rules key n k.kind) ∧ Disclosed b.boundaries key k.region.scope := by
  obtain ⟨q, fr, c, ⟨p, sits, _⟩, e, e', live, m, rfl⟩ := said
  obtain ⟨fr', _, a, _, slot, _⟩ := sits
  cases e.symm.trans a
  have mem := List.mem_of_getElem? e
  obtain ⟨rules, at_, all⟩ := honest fr mem
  exact ⟨fr, mem, slot, live, rules, at_, all c (List.mem_of_getElem? e') k m⟩

theorem point_true {world cat h key n now maximum v slot} (honest : ∀ fr ∈ h, Honest world fr)
    (f : PointFinding cat h key n now maximum (v, slot)) (kind : context.Kind)
    (is : (v, kind) = (.Allow, .Allow) ∨ (v, kind) = (.DenyPolicy, .Deny) ∨ (v, kind) = (.Conditional, .Conditional)) :
    ∃ s, slot = some s ∧ ProvesSlot world h now maximum s fun b => CellVerdict b.rules key n kind := by
  have un {P : Prop} (e : v = .Unloaded) : P := by rcases is with h | h | h <;> rw [e] at h <;> cases h
  obtain ⟨ps, w, _, _, ⟨_, law⟩ | ⟨_, bad⟩⟩ := f
  case inr => exact un (congrArg Prod.fst bad)
  cases w with
  | none => exact un (congrArg Prod.fst law)
  | some s =>
  obtain ⟨tok, law⟩ := law
  refine ⟨s, tok, ?_⟩
  have found {k : context.Kind} (has : Has (Says (Live now maximum) h s (.Target (.Concrete n)) key) k n) :
      ProvesSlot world h now maximum s fun b => CellVerdict b.rules key n k := by
    obtain ⟨c, told, rfl, within⟩ := has
    exact (says_true honest told).mono fun _ all => all.1 n within
  rcases law with ⟨_, e⟩ | ⟨_, ⟨has, e⟩ | ⟨_, ⟨has, e⟩ | ⟨_, ⟨has, e⟩ | ⟨_, e⟩⟩⟩⟩
  · exact un e
  case' inr.inr.inr.inr => exact un e
  all_goals
    dsimp only at e; subst e
    rcases is with h | h | h <;> cases h
    exact found has

theorem part_le {x : Path} {s} (m : s ∈ x) : s.length ≤ PathBytes x := by
  unfold PathBytes
  suffices s.length ≤ (x.map List.length).sum by omega
  induction x with
  | nil => cases m
  | cons a x ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp m with rfl | m
    · omega
    · have := ih m; omega

/-- These rules allow the key at every name the wildcard stands for, and do so from its common
    prefix, beneath which no private rule is permitted. -/
def Throughout (b : Basis) (key : Str) (q : domain.Pattern) : Prop :=
  (∀ n, Stands q n → CellVerdict b.rules key n .Allow) ∧ ((∃ n, Stands q n) →
    (∀ n, Realizes q (Region.namePath n) → BoundedPath (Region.namePath n) → CellVerdict b.rules key n .Allow) ∧
    (∃ f : name.Name, f.segments.val <+: leading q.atoms.val ∧ CellVerdict b.rules key f .Allow) ∧
    ¬ Grants.PrivateBelow b.boundaries key q)

/-- The leading literals are as many as the pattern's fixed length counts. -/
theorem leading_length (q : domain.Pattern) : Grants.FixedLength q = (leading q.atoms.val).length := by
  unfold Grants.FixedLength
  induction q.atoms.val with
  | nil => rfl
  | cons a atoms ih => cases a <;> simp [List.takeWhile, Grants.LiteralAtom, leading, ih]

/-- A key open at a scope above the wildcard's variable part is open throughout the wildcard. -/
theorem disclosed_below {bs : Slice policy.document.Boundary} {key q} {scope : name.Name} (h : Disclosed bs key scope)
    (above : scope.segments.val <+: leading q.atoms.val) : ¬ Grants.PrivateBelow bs key q := by
  obtain ⟨anchor, under, open_⟩ := h
  rintro ⟨b, mb, same, deep, fits⟩
  have pre : anchor.segments.val <+: leading q.atoms.val := under.trans above
  let region : domain.Pattern := ⟨⟨anchor.segments.val.map .Literal, by rw [List.length_map]; exact anchor.segments.bound⟩⟩
  have here : leading region.atoms.val = anchor.segments.val := by
    change leading (anchor.segments.val.map .Literal) = _
    induction anchor.segments.val with
    | nil => rfl
    | cons x xs ih => simp [leading, ih]
  refine open_ region rfl ⟨b, mb, same, ?_, fun k lt x y at_ lit => ?_⟩
  · rw [leading_length, here]; rw [leading_length] at deep; have := pre.length_le; omega
  · have hk : k < anchor.segments.val.length := by have := lt; simp only [region, List.length_map] at this; omega
    have hl : k < (leading q.atoms.val).length := Nat.lt_of_lt_of_le hk pre.length_le
    have hy : y = anchor.segments.val[k] := by
      have : (anchor.segments.val.map domain.Atom.Literal)[k]? = some (.Literal y) := lit
      rw [List.getElem?_map, List.getElem?_eq_getElem hk] at this
      exact (domain.Atom.Literal.inj (Option.some.inj this)).symm
    have at_q := leading_at hl
    rw [← pre.getElem hk, ← hy] at at_q
    have hq : k < q.atoms.val.length := (List.getElem?_eq_some_iff.mp at_q).1
    exact fits k (by have := lt; omega) x y at_ at_q

/-- An ALLOW on a wildcard is every name's; a DENY is some name's. -/
theorem sweep_true {world cat h key q now maximum v tok} (honest : ∀ fr ∈ h, Honest world fr)
    (f : SweepFinding cat h key q now maximum (v, tok)) :
    (v = .Allow → ∃ s, tok = some s ∧ ProvesSlot world h now maximum s fun b => Throughout b key q) ∧
    (v = .DenyPolicy → ∃ s, tok = some s ∧ ProvesSlot world h now maximum s fun b =>
      ∃ n, Realizes q (Region.namePath n) ∧ BoundedPath (Region.namePath n) ∧ CellVerdict b.rules key n .Deny) := by
  have un {P : Prop} (e : v = .Unloaded) : (v = .Allow → P) ∧ (v = .DenyPolicy → P) := by subst e; exact ⟨nofun, nofun⟩
  obtain ⟨ps, cs, w, fixed, _, cands, _, at_, ⟨_, bad⟩ | ⟨some_, law⟩⟩ := f
  · cases bad; exact ⟨nofun, nofun⟩
  cases w with
  | none => cases law; exact ⟨nofun, nofun⟩
  | some t =>
  obtain ⟨tok, law⟩ := law
  dsimp only at tok law
  rcases law with ⟨_, e⟩ | ⟨_, ⟨⟨k, told, kind, spans⟩, e⟩ | ⟨_, ⟨⟨k, told, kind, c, mc, x, real, under, bounded, open_⟩, e⟩ | ⟨_, e⟩⟩⟩ <;> subst e
  · exact ⟨nofun, nofun⟩
  · refine ⟨fun _ => ⟨t, tok, (says_true honest told).mono fun b ⟨all, shown⟩ => ?_⟩, nofun⟩
    rw [kind] at all
    refine ⟨fun n stands => all n (spans_all some_ cands at_ spans stands), fun ⟨n0, stands⟩ => ?_⟩
    obtain ⟨c, mc⟩ := List.exists_mem_of_ne_nil cs some_
    obtain ⟨p, _, narrow⟩ := (cands c).mp mc
    have first := fixed_leading at_ stands
    have clear {n} (real : Realizes q (Region.namePath n)) (small : BoundedPath (Region.namePath n)) :
        ∀ h ∈ k.region.holes.val, ¬ Covers h n := fun h m under =>
      spans.2 h m ⟨c, mc, _, (narrow_same narrow _).mpr real, name_path_mono.mp under, small, by simp [Vec.new]⟩
    refine ⟨fun n real small => all n ⟨spans.1.trans (first.trans (leading_under real)), clear real small⟩, ⟨fixed, first,
      all fixed ⟨spans.1, fun h m under => clear stands.2 (ProjectionMeaning.path_bounded stands.1) h m (under.trans (fixed_covers at_ stands))⟩⟩, disclosed_below shown (spans.1.trans first)⟩
  · refine ⟨nofun, fun _ => ⟨t, tok, (says_true honest told).mono fun b ⟨all, _⟩ => ?_⟩⟩
    obtain ⟨p, _, narrow⟩ := (cands c).mp mc
    have few : ∀ s ∈ x, s.length < UScalarTy.Usize.size := fun s m => by
      have : s.length ≤ PathBytes x := part_le m
      exact Nat.lt_of_le_of_lt (Nat.le_trans this bounded.2) (by decide)
    let segs : List Str := x.pmap (fun s h => ⟨⟨s, h⟩⟩) few
    let n : name.Name := ⟨⟨Vec.new _⟩, ⟨segs, by simp only [segs, List.length_pmap]; exact Nat.lt_of_le_of_lt bounded.1 (by decide)⟩⟩
    have path : Region.namePath n = x := by
      change (x.pmap _ few).map NameFields.octets = x
      rw [List.map_pmap]; exact (List.pmap_eq_map ..).trans (List.map_id _)
    refine ⟨n, by rw [path]; exact (narrow_same narrow _).mp real, by rw [path]; exact bounded, ?_⟩
    rw [← kind]
    exact all n ⟨name_path_mono.mpr (by rw [path]; exact under), fun h m cov => open_ h m (by rw [← path]; exact name_path_mono.mp cov)⟩
  · exact ⟨nofun, nofun⟩

/-! ## The checks of a call -/

/-- What these rules must give for the client to have said ALLOW to this check. -/
def Granted (b : Basis) (c : request.Check) : Prop :=
  match c.address with
  | .Concrete n => CellVerdict b.rules c.permission.key n .Allow
  | .Wildcard q => Throughout b c.permission.key q
  | .Missing qs => ∀ q ∈ qs.val, Throughout b c.permission.key q
  | .Unknown | .Unbound => False

/-- What these rules must give for the client to have refused over this check. -/
def Refused (b : Basis) (c : request.Check) : Prop :=
  match c.address with
  | .Concrete n => CellVerdict b.rules c.permission.key n .Deny
  | .Wildcard q => ∃ n, Realizes q (Region.namePath n) ∧ BoundedPath (Region.namePath n) ∧ CellVerdict b.rules c.permission.key n .Deny
  | _ => False

/-- A frame's rules, once named by its stamp, are fixed by service, subject and token. -/
def Coherent (world : World) : Prop :=
  ∀ a b, a.service = b.service → a.subject = b.subject → a.token = b.token → ∀ r s, world a r → world b s → r = s

/-- Every frame was answered for one caller of one service, and frames sharing a slot share a token. -/
def OneCaller (h : List client.Frame) : Prop :=
  ∀ a ∈ h, ∀ b ∈ h, a.stamp.service = b.stamp.service ∧ a.stamp.subject = b.stamp.subject ∧ (a.slot = b.slot → a.stamp.token = b.stamp.token)

theorem one_caller {c : client.Client} (state : Client.WellState c) : OneCaller c.history.val := fun a ma b mb => by
  have x := state.frames a ma; have y := state.frames b mb
  refine ⟨Option.some.inj (x.1.symm.trans y.1), Option.some.inj (x.2.symm.trans y.2), fun eq => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ma
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mb
  exact state.slots.2.2 i j hi hj eq

theorem one_slot_rules {world h now maximum s} {Φ Ψ : Basis → Prop} (coherent : Coherent world) (one : OneCaller h)
    (a : ProvesSlot world h now maximum s Φ) (b : ProvesSlot world h now maximum s Ψ) : ProvesSlot world h now maximum s fun r => Φ r ∧ Ψ r := by
  obtain ⟨fa, ma, sa, la, ra, wa, pa⟩ := a
  obtain ⟨fb, mb, sb, _, rb, wb, pb⟩ := b
  obtain ⟨svc, sub, sameTok⟩ := one fa ma fb mb
  cases coherent _ _ svc sub (sameTok (sa.trans sb.symm)) _ _ wa wb
  exact ⟨fa, ma, sa, la, ra, wa, pa, pb⟩

theorem all_slot_rules {α : Type} {world h now maximum s} {Φ : α → Basis → Prop} (coherent : Coherent world) (one : OneCaller h)
    {xs : List α} (some_ : xs ≠ []) (each : ∀ x ∈ xs, ProvesSlot world h now maximum s (Φ x)) :
    ProvesSlot world h now maximum s fun r => ∀ x ∈ xs, Φ x r := by
  induction xs with
  | nil => exact (some_ rfl).elim
  | cons x xs ih =>
    have here := each x List.mem_cons_self
    by_cases e : xs = []
    · subst e; exact here.mono fun r p y m => by cases List.mem_singleton.mp m; exact p
    · refine (one_slot_rules coherent one here (ih e fun y m => each y (List.mem_cons_of_mem _ m))).mono fun r p y m => ?_
      rcases List.mem_cons.mp m with rfl | m
      · exact p.1
      · exact p.2 y m

/-- The same when some of them hold of any rules at all, once one snapshot is proved. -/
theorem all_slot_or_free {α : Type} {world h now maximum s} {Φ : α → Basis → Prop} (coherent : Coherent world) (one : OneCaller h)
    (base : ProvesSlot world h now maximum s fun _ => True) {xs : List α} (each : ∀ x ∈ xs, ProvesSlot world h now maximum s (Φ x) ∨ ∀ r, Φ x r) :
    ProvesSlot world h now maximum s fun r => ∀ x ∈ xs, Φ x r := by
  induction xs with
  | nil => exact base.mono fun _ _ _ m => absurd m List.not_mem_nil
  | cons x xs ih =>
    have rest := ih fun y m => each y (List.mem_cons_of_mem _ m)
    rcases each x List.mem_cons_self with here | free
    · refine (one_slot_rules coherent one here rest).mono fun r p y m => ?_
      rcases List.mem_cons.mp m with rfl | m
      · exact p.1
      · exact p.2 y m
    · refine rest.mono fun r p y m => ?_
      rcases List.mem_cons.mp m with rfl | m
      · exact free r
      · exact p y m

theorem paired {α β : Type} {R : α → β → Prop} {xs ys} (h : List.Forall₂ R xs ys) : ∀ x ∈ xs, ∃ y ∈ ys, R x y := by
  induction h with
  | nil => exact fun _ m => absurd m List.not_mem_nil
  | cons one _ ih =>
    intro x m
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_, List.mem_cons_self, one⟩
    · obtain ⟨y, my, r⟩ := ih x m; exact ⟨y, List.mem_cons_of_mem _ my, r⟩

section
variable {world : World} {s : client.Advice} {m : descriptor.Method} {checks : List request.Check} {ceiling : policy.Ceiling}
  {now : freshness.Timestamp} (honest : ∀ fr ∈ s.history.val, Honest world fr)
include honest

theorem finds_granted {c fs t} (coherent : Coherent world) (one : OneCaller s.history.val) (some_ : fs ≠ [])
    (f : Finds s m now c (some fs)) (all : ∀ f ∈ fs, f = (client.Verdict.Allow, some t)) :
    ProvesSlot world s.history.val now s.maximum t (Granted · c) := by
  unfold Finds at f
  unfold Granted
  cases a : c.address <;> rw [a] at f <;> dsimp only at f ⊢
  · cases f
  · obtain ⟨f, law, eq⟩ := f; cases eq
    cases all f List.mem_cons_self
    obtain ⟨_, e, p⟩ := point_true honest law .Allow (.inl rfl); cases e; exact p
  · rcases f with ⟨_, bad⟩ | ⟨_, f, law, eq⟩
    · cases bad
    cases eq; cases all f List.mem_cons_self
    obtain ⟨_, e, p⟩ := (sweep_true honest law).1 rfl; cases e; exact p
  · rcases f with ⟨_, bad⟩ | ⟨_, fs', each, eq⟩
    · cases bad
    cases eq
    refine all_slot_rules coherent one (fun none_ => some_ (by rw [none_] at each; cases each; rfl)) fun q mq => ?_
    obtain ⟨f, mf, ⟨v, t'⟩, law, eq⟩ := paired each q mq
    rw [all f mf] at eq
    have ev : client.Verdict.Allow = if v = .Allow then .Allow else .Unloaded := congrArg Prod.fst eq
    have et : some t = t' := congrArg Prod.snd eq
    by_cases ok : v = .Allow
    · subst ok; subst et
      obtain ⟨_, e, p⟩ := (sweep_true honest law).1 rfl; cases e; exact p
    · rw [ite_eq_right ok] at ev; cases ev
  · cases f; cases all _ List.mem_cons_self

omit honest in
/-- A check with nothing to find is one any rules grant. -/
theorem finds_free {c} (f : Finds s m now c (some [])) (rules) : Granted rules c := by
  unfold Finds at f
  unfold Granted
  cases a : c.address <;> rw [a] at f <;> dsimp only at f ⊢
  · cases f
  · obtain ⟨_, _, eq⟩ := f; cases eq
  · rcases f with ⟨_, bad⟩ | ⟨_, _, _, eq⟩
    · cases bad
    · cases eq
  · rcases f with ⟨_, bad⟩ | ⟨_, _, each, eq⟩
    · cases bad
    cases eq
    intro q mq
    obtain ⟨_, m, _⟩ := paired each q mq
    exact absurd m List.not_mem_nil
  · cases f

/-- The client answers this check itself: it is not one whose rows only the server can filter or resolve. -/
structure Direct (m : descriptor.Method) (c : request.Check) : Prop where
  wildcard : ∀ q, c.address = .Wildcard q → ¬ Shorthand m c
  missing : ∀ qs, c.address = .Missing qs → ¬ (Shorthand m c ∧ Dashed c)

omit honest in
theorem finds_direct {c fs} (f : Finds s m now c (some fs)) : Direct m c := by
  constructor <;> intro q a <;> unfold Finds at f <;> rw [a] at f
  all_goals
    rcases f with ⟨_, bad⟩ | ⟨no, _⟩
    · cases bad
    · exact no

/-- A wildcard is as deep as some pattern this catalog declares for the check's key. -/
def Patterned (cat : descriptor.Catalog) (c : request.Check) : Prop :=
  ∀ q, c.address = .Wildcard q → ∃ e ∈ cat.keys.val, ∃ p ∈ e.patterns.val, p.atoms.val.length = q.atoms.val.length

omit honest in
theorem finds_patterned {c fs t} (f : Finds s m now c (some fs)) (all : ∀ f ∈ fs, f = (client.Verdict.Allow, some t)) : Patterned s.catalog c := fun q a => by
  unfold Finds at f; rw [a] at f
  rcases f with ⟨_, bad⟩ | ⟨_, f, law, eq⟩
  · cases bad
  cases eq; cases all f List.mem_cons_self
  obtain ⟨ps, cs, _, _, pats, cands, _, _, ⟨_, bad⟩ | ⟨some_, _⟩⟩ := law
  · cases bad
  obtain ⟨c, mc⟩ := List.exists_mem_of_ne_nil cs some_
  obtain ⟨p, mp, narrow⟩ := (cands c).mp mc
  rcases pats with ⟨e, entry, rfl⟩ | ⟨_, rfl⟩
  · exact ⟨e, entry.mem, p, mp, narrow.1⟩
  · cases mp

/-- **Client ALLOW.** One live snapshot's own rules allow every check of the call, at every name it could mean. -/
theorem allow_true (coherent : Coherent world) (one : OneCaller s.history.val)
    (v : Evaluated s m checks ceiling now .Allow) : (∀ c ∈ checks, Selectors.Permits ceiling c.permission ∧ Direct m c ∧ Patterned s.catalog c) ∧ checks ≠ [] ∧
      ∃ t, Proves world s.history.val now s.maximum t fun rules => ∀ c ∈ checks, Granted rules c := by
  rcases v with ⟨_, bad⟩ | ⟨free, ⟨_, bad⟩ | ⟨found, each, comb⟩⟩
  · cases bad
  · cases bad
  obtain ⟨some_, t, all⟩ := comb.allow
  have nonempty : checks ≠ [] := by rintro rfl; cases each; exact some_ rfl
  refine ⟨fun c mc => ⟨Classical.byContradiction fun no => free ⟨c, mc, no⟩, let ⟨_, mf, f⟩ := paired each c mc
    ⟨finds_direct f, finds_patterned f fun g mg => all g (List.mem_flatten.mpr ⟨_, mf, mg⟩)⟩⟩, nonempty, ?_⟩
  have settled {c fs} (mf : fs ∈ found) (some_ : fs ≠ []) (f : Finds s m now c (some fs)) :=
    finds_granted honest coherent one some_ f fun g mg => all g (List.mem_flatten.mpr ⟨fs, mf, mg⟩)
  have base : ProvesSlot world s.history.val now s.maximum t fun _ => True := by
    obtain ⟨g, mg⟩ := List.exists_mem_of_ne_nil _ some_
    obtain ⟨fs, mf, mg⟩ := List.mem_flatten.mp mg
    obtain ⟨c, _, f⟩ := ProjectionServer.behind each fs mf
    exact (settled mf (List.ne_nil_of_mem mg) f).mono fun _ _ => trivial
  exact (all_slot_or_free coherent one base fun c mc => by
    obtain ⟨fs, mf, f⟩ := paired each c mc
    by_cases e : fs = []
    · subst e; exact .inr (finds_free f)
    · exact .inl (settled mf e f)).toProves

/-- **Client DENY.** The refusing check is one a live snapshot's own rules refuse. -/
theorem deny_true (v : Evaluated s m checks ceiling now .DenyPolicy) :
    ∃ c ∈ checks, Direct m c ∧ ∃ t, Proves world s.history.val now s.maximum t (Refused · c) := by
  rcases v with ⟨_, bad⟩ | ⟨_, ⟨_, bad⟩ | ⟨found, each, comb⟩⟩
  · cases bad
  · cases bad
  obtain ⟨g, mg, deny⟩ := comb.deny
  obtain ⟨fs, mf, mg⟩ := List.mem_flatten.mp mg
  obtain ⟨c, mc, f⟩ := ProjectionServer.behind each fs mf
  refine ⟨c, mc, finds_direct f, ?_⟩
  unfold Finds at f
  unfold Refused
  cases a : c.address <;> rw [a] at f <;> dsimp only at f ⊢
  · cases f
  · obtain ⟨⟨v, tok⟩, law, eq⟩ := f; cases eq
    cases List.mem_singleton.mp mg
    dsimp only at deny; subst deny
    obtain ⟨t, _, p⟩ := point_true honest law .Deny (.inr (.inl rfl)); exact p.toProves
  · rcases f with ⟨_, bad⟩ | ⟨_, ⟨v, tok⟩, law, eq⟩
    · cases bad
    cases eq; cases List.mem_singleton.mp mg
    dsimp only at deny; subst deny
    obtain ⟨t, _, p⟩ := (sweep_true honest law).2 rfl; exact p.toProves
  · rcases f with ⟨_, bad⟩ | ⟨_, fs', ranged, eq⟩
    · cases bad
    cases eq
    obtain ⟨_, _, r, _, eq⟩ := ProjectionServer.behind ranged g mg
    rw [eq] at deny; dsimp only at deny; split at deny <;> cases deny
  · cases f; cases List.mem_singleton.mp mg; cases deny
end

/-- Enforcement of every concrete check a client was told it may make, whatever the facts. -/
theorem granted_enforced {b c n} (g : Granted b c) (at_ : c.address = .Concrete n)
    (facts : policy.Facts) (errors : policy.ErrorPolicy) (subject revision : Str) :
    Decision.Allows b.rules c.permission.key n facts errors subject revision := by
  unfold Granted at g; rw [at_] at g
  exact ProjectionMeaning.allow_enforced g facts errors subject revision

theorem refused_enforced {b c n} (g : Refused b c) (at_ : c.address = .Concrete n)
    (facts : policy.Facts) (errors : policy.ErrorPolicy) (subject revision : Str) :
    ¬ Decision.Allows b.rules c.permission.key n facts errors subject revision := by
  unfold Refused at g; rw [at_] at g
  exact ProjectionMeaning.deny_enforced g facts errors subject revision

/-! ## After any history -/

open Client ClientHistory History

/-- **The chain, joined.** Start a client, run any finite list of calls on replies
    the server gave, then ask about any checks. The answer is defined, and if it is ALLOW
    one unexpired snapshot's rules allow all of them; if DENY, its rules refuse one. -/
theorem advice_true {world : World} (coherent : Coherent world) {c inputs outputs last} (trace : Trace ClientHistory.Law c inputs outputs last)
    (state : WellState c) (empty : c.history.val = []) (arrived : ∀ i ∈ inputs, Arrives i) (sincere : Sincere world inputs)
    (calls : inputs.length ≤ 2 ^ 38) (final : WellState last) (m : descriptor.Method) (checks : Slice request.Check) (ceiling : policy.Ceiling)
    (now : freshness.Timestamp) (maximum : context.Profile) (ask : ∀ c ∈ checks.val, Askable c)
    (room : (checks.val.map width).sum < UScalarTy.Usize.size) (held : InMemory last.history.val) :
    ∃ v, client.Advice.evaluate_checks ⟨last.catalog, last.history, now, maximum⟩ m checks ceiling now = .ok v ∧
      Evaluated ⟨last.catalog, last.history, now, maximum⟩ m checks.val ceiling now v ∧
      (v = .Allow → ∃ t, Proves world last.history.val now maximum t fun rules => ∀ c ∈ checks.val, Granted rules c) ∧
      (v = .DenyPolicy → ∃ c ∈ checks.val, Direct m c ∧ ∃ t, Proves world last.history.val now maximum t (Refused · c)) := by
  have honest := history_honest trace empty sincere
  obtain ⟨v, run, law⟩ := evaluate_checks ⟨last.catalog, last.history, now, maximum⟩ (history_clean trace state empty arrived calls held) m checks ceiling now ask room
  refine ⟨v, run, law, ?_, ?_⟩ <;> rintro rfl
  · exact (allow_true honest coherent (one_caller final) law).2.2
  · exact deny_true honest law

#print axioms advice_true
#print axioms granted_enforced
#print axioms refused_enforced
end AuthzProof.AdviceTruth
