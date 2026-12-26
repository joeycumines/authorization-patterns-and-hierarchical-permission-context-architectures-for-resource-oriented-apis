module
public import AuthzProof.PlanPairs
public import AuthzProof.AdviceEnforced

/-! §3.4. **One name under two views of its aliases.** The client widens every segment it
    was told may stand for something else, and the server resolves it. What the client
    then asks about covers what the server decides: the resolved name is one of those the
    range stands for, a wildcard stays inside it, and a name resolved to nothing leaves
    the server a range no wider than the client's. -/

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
set_option linter.deprecated.syntax false
set_option autoImplicit false

namespace AuthzProof.AliasViews
open PlanPlaces PlanAddress AddressBindingRanges RequestAddress SchemaRules
open Hierarchy (Describes OpenID Realizes above Binds)
open PlanNames (Resolved Shown weight)
open AdviceTruth (Stands)
open CatalogRegisterMethodsKeys (ParentFold)

abbrev Atoms := List domain.Atom

theorem dash_invalid : ¬ Segment Dash.bytes.val := fun h => h.2.2.2.1 rfl

theorem segment_plain {s : Str} (h : Segment s.bytes.val) : s ≠ Dash := fun e => dash_invalid (e ▸ h)

/-! ## Wider patterns -/

/-- Everything `b` matches, `a` matches, and a literal of `a` is the same in `b`. -/
def AtomWider (a b : domain.Atom) : Prop :=
  match a with
  | .Literal w => b = .Literal w
  | .Id _ => ∀ bs, Describes b bs → OpenID bs

def Wider (r q : domain.Pattern) : Prop := List.Forall₂ AtomWider r.atoms.val q.atoms.val

theorem AtomWider.describes {a b bs} (h : AtomWider a b) (d : Describes b bs) : Describes a bs := by
  cases a with
  | Literal w => cases h; exact d
  | Id v => exact h bs d

theorem wider_at {xs ys : Atoms} (h : List.Forall₂ AtomWider xs ys) {i : Nat} {a b : domain.Atom} (x : xs[i]? = some a) (y : ys[i]? = some b) : AtomWider a b :=
  PlanPairs.each_at h x y

theorem Wider.realizes {r q x} (h : Wider r q) (real : Realizes q x) : Realizes r x := by
  refine ⟨h.length_eq.trans real.1, fun i hi hj => ?_⟩
  have hq : i < q.atoms.val.length := by rw [← h.length_eq]; exact hi
  exact (wider_at h (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hq)).describes (real.2 i hq hj)

theorem Wider.stands {r q n} (h : Wider r q) (s : Stands q n) : Stands r n := ⟨s.1, h.realizes s.2⟩

theorem wider_take {xs ys : Atoms} (h : List.Forall₂ AtomWider xs ys) (n : Nat) : List.Forall₂ AtomWider (xs.take n) (ys.take n) := by
  induction h generalizing n with
  | nil => simp
  | cons one _ ih => cases n with | zero => exact .nil | succ n => exact .cons one (ih n)

theorem Wider.parent {r q} (h : Wider r q) : Wider (PatternParent r) (PatternParent q) := by
  change List.Forall₂ _ (above r.atoms.val) (above q.atoms.val)
  unfold above
  rw [h.length_eq]
  exact wider_take h _

theorem wider_leading {xs ys : Atoms} (h : List.Forall₂ AtomWider xs ys) : PlanNames.leading xs <+: PlanNames.leading ys := by
  induction h with
  | nil => exact List.prefix_rfl
  | @cons a b _ _ one _ ih =>
    cases a with
    | Id v => exact List.nil_prefix
    | Literal w =>
      have : b = .Literal w := one
      subst this
      exact List.cons_prefix_cons.mpr ⟨rfl, ih⟩

theorem Wider.private_ {bs key r q} (h : Wider r q) (p : Grants.PrivateBelow bs key q) : Grants.PrivateBelow bs key r := by
  obtain ⟨b, mb, same, deep, fits⟩ := p
  have short := (wider_leading h).length_le
  rw [← AdviceTruth.leading_length, ← AdviceTruth.leading_length] at short
  refine ⟨b, mb, same, Nat.lt_of_le_of_lt short deep, fun k hk x y hx hy => ?_⟩
  have hr := (List.getElem?_eq_some_iff.mp hy).1
  have hq : k < q.atoms.val.length := by rw [← h.length_eq]; exact hr
  have lit : q.atoms.val[k] = .Literal y := wider_at h hy (List.getElem?_eq_getElem hq)
  exact fits k (by rw [← h.length_eq]; exact hk) x y hx (by rw [List.getElem?_eq_getElem hq, lit])

/-! ## Narrowing, place by place -/

theorem narrowed_at {wild ps ss qs} (h : Narrowed wild ps ss qs) {i : Nat} {p : domain.Atom} {s : Str} (x : ps[i]? = some p) (y : ss[i]? = some s) :
    ∃ q, qs[i]? = some q ∧ Narrow wild p s q := by
  induction h generalizing i with
  | nil => simp at x
  | cons one _ ih =>
    cases i with
    | zero => simp at x y; subst x; subst y; exact ⟨_, rfl, one⟩
    | succ i => simpa using ih (by simpa using x) (by simpa using y)

theorem narrowed_make {wild : List Str} {ps : Atoms} {ss : List Str} (len : ps.length = ss.length)
    (each : ∀ (i : Nat) (p : domain.Atom) (s : Str), ps[i]? = some p → ss[i]? = some s → ∃ q, Narrow wild p s q) : ∃ qs, Narrowed wild ps ss qs := by
  induction ps generalizing ss with
  | nil => cases ss with | nil => exact ⟨[], .nil⟩ | cons => cases len
  | cons p ps ih =>
    cases ss with
    | nil => cases len
    | cons s ss =>
      obtain ⟨q, one⟩ := each 0 p s rfl rfl
      obtain ⟨qs, rest⟩ := ih (Nat.succ.inj len) fun i a b x y => each (i + 1) a b (by simpa using x) (by simpa using y)
      exact ⟨q :: qs, .cons one rest⟩

/-- What is left at a place is the segment written there, or an open ID where `-` was. -/
theorem narrow_left {wild p s q} (h : Narrow wild p s q) : (s = Dash ∧ ∃ v, p = .Id v ∧ v ∈ wild ∧ q = .Id v) ∨ (s ≠ Dash ∧ Segment s.bytes.val ∧ q = .Literal s) := by
  cases h with
  | openId m => exact .inl ⟨rfl, _, rfl, m, rfl⟩
  | literal ne seg => exact .inr ⟨ne, seg, rfl⟩
  | id ne seg => exact .inr ⟨ne, seg, rfl⟩

theorem wider_of {r q : domain.Pattern} (len : r.atoms.val.length = q.atoms.val.length)
    (each : ∀ (i : Nat) (a b : domain.Atom), r.atoms.val[i]? = some a → q.atoms.val[i]? = some b → AtomWider a b) : Wider r q :=
  PlanPairs.each_of len each

/-- Two patterns narrowed by the same text differ only in what they call an open ID. -/
theorem narrows_alike {w w' p p' ss q q' r} (h : Narrows w p ss q) (g : Narrows w' p' ss q') (wide : Wider r q) : Wider r q' := by
  have lh := Narrowed.lengths h
  have lg := Narrowed.lengths g
  refine wider_of (by rw [wide.length_eq]; omega) fun i a b x y => ?_
  have hi := (List.getElem?_eq_some_iff.mp y).1
  obtain ⟨c, hc, one⟩ := narrowed_at h (List.getElem?_eq_getElem (i := i) (by omega)) (List.getElem?_eq_getElem (i := i) (by omega))
  obtain ⟨d, hd, two⟩ := narrowed_at g (List.getElem?_eq_getElem (i := i) (by omega)) (List.getElem?_eq_getElem (i := i) (by omega))
  cases Option.some.inj (hd.symm.trans y)
  have left := wider_at wide x hc
  rcases narrow_left one with ⟨e, v, _, _, rfl⟩ | ⟨ne, _, rfl⟩
  · rcases narrow_left two with ⟨_, u, _, _, rfl⟩ | ⟨ne, _⟩
    · cases a with
      | Literal _ => cases (left : domain.Atom.Id v = _)
      | Id _ => exact fun _ d => d
    · exact (ne e).elim
  · rcases narrow_left two with ⟨e, _⟩ | ⟨_, _, rfl⟩
    · exact (ne e).elim
    · exact left

/-! ## A resolved name beside a hinted one -/

/-- How a server's resolution of a name may differ from its client's: only at places the
    client was told of, each of which holds an ID in both, and within the size of a name. -/
structure Tracks (cs ss : List Str) (cg sg : List Std.Usize) : Prop where
  len : cs.length = ss.length
  same : ∀ (i : Nat), i ∉ cg.map UScalar.val → i ∉ sg.map UScalar.val ∧ cs[i]? = ss[i]?
  mine : ∀ i ∈ cg.map UScalar.val, ∀ s : Str, cs[i]? = some s → Segment s.bytes.val
  theirs : ∀ i ∈ cg.map UScalar.val, ∀ s : Str, ss[i]? = some s → Segment s.bytes.val
  text : ∀ s ∈ ss, Utf8Valid s.bytes.val
  size : (spelling ss).length ≤ 65536

/-- The server found everything it looked for: its segments stand as they are. -/
theorem Tracks.found {cs ss cg sg} (t : Tracks cs ss cg sg) : Tracks cs ss cg [] :=
  ⟨t.len, fun i no => ⟨by simp, (t.same i no).2⟩, t.mine, t.theirs, t.text, t.size⟩

theorem gap_vars {atoms gaps vars} (h : GapVariables atoms gaps vars) : (∀ i ∈ gaps, ∃ v ∈ vars, atoms[i.val]? = some (.Id v)) ∧
    ∀ v ∈ vars, ∃ i ∈ gaps, atoms[i.val]? = some (.Id v) := by
  induction h with
  | nil => simp
  | cons at_ _ ih =>
    refine ⟨fun i m => ?_, fun v m => ?_⟩
    · rcases List.mem_cons.mp m with rfl | m
      · exact ⟨_, List.mem_cons_self, at_⟩
      · obtain ⟨v, mv, e⟩ := ih.1 i m; exact ⟨v, List.mem_cons_of_mem _ mv, e⟩
    · rcases List.mem_cons.mp m with rfl | m
      · exact ⟨_, List.mem_cons_self, at_⟩
      · obtain ⟨i, mi, e⟩ := ih.2 v m; exact ⟨i, List.mem_cons_of_mem _ mi, e⟩

theorem gap_make {atoms : Atoms} {gaps : List Std.Usize} (h : ∀ i ∈ gaps, ∃ v, atoms[i.val]? = some (.Id v)) : ∃ vars, GapVariables atoms gaps vars := by
  induction gaps with
  | nil => exact ⟨[], .nil⟩
  | cons i gaps ih =>
    obtain ⟨v, e⟩ := h i List.mem_cons_self
    obtain ⟨vs, rest⟩ := ih fun j m => h j (List.mem_cons_of_mem _ m)
    exact ⟨v :: vs, .cons e rest⟩

theorem mem_gap {gaps : List Std.Usize} {i : Std.Usize} : i.val ∈ gaps.map UScalar.val ↔ i ∈ gaps :=
  ⟨fun m => by obtain ⟨j, mj, e⟩ := List.mem_map.mp m; cases UScalar.val_inj e; exact mj, fun m => List.mem_map.mpr ⟨i, m, rfl⟩⟩

def Masked (segs : List Str) (gaps : List Std.Usize) (wide : List Str) : Prop :=
  wide.length = segs.length ∧ ∀ (i : Nat) (t : Str), wide[i]? = some t → MaskedAt segs gaps i t

theorem Masked.in_ {segs gaps wide} (h : Masked segs gaps wide) {i : Nat} {t : Str} (at_ : wide[i]? = some t) (m : i ∈ gaps.map UScalar.val) : t = Dash := by
  obtain ⟨_, _, law⟩ := h.2 i t at_; rwa [ite_eq_left m] at law

theorem Masked.out {segs gaps wide} (h : Masked segs gaps wide) {i : Nat} {t : Str} (at_ : wide[i]? = some t) (m : i ∉ gaps.map UScalar.val) : segs[i]? = some t ∧ Ordinary t := by
  obtain ⟨o, eo, law⟩ := h.2 i t at_
  rw [ite_eq_right m] at law
  exact ⟨law.1 ▸ eo, law.1 ▸ law.2⟩

theorem Masked.none {segs} (h : ∀ s ∈ segs, Ordinary s) : Masked segs [] segs :=
  ⟨rfl, fun i t at_ => ⟨t, at_, by simp; exact h t (List.mem_of_getElem? at_)⟩⟩

section
variable {cs ss wc ws wild : List Str} {cg sg : List Std.Usize} {p r : domain.Pattern}

/-- **A pattern the client's range came from also fits what the server resolved**, and no more widely. -/
theorem fits_server (t : Tracks cs ss cg sg) (reg : Regular p) (mc : Masked cs cg wc) (ms : Masked ss sg ws)
    (h : Widens wc cg wild p r) : ∃ q, Widens ws sg wild p q ∧ Wider r q := by
  obtain ⟨vars, gaps, narrow⟩ := h
  have lens := Narrowed.lengths narrow
  have under {i : Std.Usize} (m : i ∈ sg) : i ∈ cg := by
    refine Classical.byContradiction fun no => (t.same i.val fun m' => no (mem_gap.mp m')).1 (mem_gap.mpr m)
  obtain ⟨own, gaps'⟩ := gap_make (atoms := p.atoms.val) (gaps := sg) fun i m => by
    obtain ⟨v, _, e⟩ := (gap_vars gaps).1 i (under m); exact ⟨v, e⟩
  have turn : ∀ (i : Nat) (a : domain.Atom) (s : Str), p.atoms.val[i]? = some a → ws[i]? = some s → ∃ q, Narrow (wild ++ own) a s q ∧
      ∀ c, r.atoms.val[i]? = some c → AtomWider c q := by
    intro i a s ha hs
    have hi := (List.getElem?_eq_some_iff.mp ha).1
    obtain ⟨c, hc, one⟩ := narrowed_at narrow ha (List.getElem?_eq_getElem (i := i) (by omega))
    have at_c := List.getElem?_eq_getElem (l := wc) (i := i) (by omega)
    have only {q} (w : AtomWider c q) : ∀ c, r.atoms.val[i]? = some c → AtomWider c q := fun c' e => by
      cases Option.some.inj (hc.symm.trans e); exact w
    by_cases gap : i ∈ cg.map UScalar.val
    · have dash := mc.in_ at_c gap
      rcases narrow_left one with ⟨_, v, rfl, _, rfl⟩ | ⟨ne, _⟩
      case inr => exact (ne dash).elim
      by_cases mine : i ∈ sg.map UScalar.val
      · have e := ms.in_ hs mine; subst e
        obtain ⟨j, mj, ej⟩ := List.mem_map.mp mine
        obtain ⟨u, mu, eu⟩ := (gap_vars gaps').1 j mj
        rw [ej, ha] at eu; cases eu
        exact ⟨_, .openId (List.mem_append_right _ mu), only fun _ d => d⟩
      · obtain ⟨e, _⟩ := ms.out hs mine
        have seg := t.theirs i gap s e
        refine ⟨_, .id (segment_plain seg) seg, only fun bs d => ?_⟩
        have : s.bytes.val = bs := d
        exact this ▸ ⟨seg, t.text s (List.mem_of_getElem? e)⟩
    · obtain ⟨no, eq⟩ := t.same i gap
      obtain ⟨e, _⟩ := ms.out hs no
      obtain ⟨e', _⟩ := mc.out at_c gap
      have same : wc[i] = s := Option.some.inj (e'.symm.trans (eq.trans e))
      rw [same] at one
      cases one with
      | @openId v m =>
        refine ⟨_, .openId (List.mem_append_left _ ?_), only fun _ d => d⟩
        rcases List.mem_append.mp m with m | m
        · exact m
        · obtain ⟨j, mj, ej⟩ := (gap_vars gaps).2 v m
          exact (gap (reg.once i j.val v ha ej ▸ mem_gap.mpr mj)).elim
      | literal ne seg => exact ⟨_, .literal ne seg, only rfl⟩
      | id ne seg => exact ⟨_, .id ne seg, only rfl⟩
  have len : p.atoms.val.length = ws.length := by rw [ms.1, ← t.len, ← mc.1]; exact lens.1
  obtain ⟨qs, made⟩ := narrowed_make len fun i a s ha hs => (turn i a s ha hs).imp fun _ h => h.1
  have lq := Narrowed.lengths made
  let q : domain.Pattern := ⟨⟨qs, by rw [lq.2]; exact p.atoms.bound⟩⟩
  refine ⟨q, ⟨own, gaps', made⟩, wider_of (by change _ = qs.length; omega) fun i c b hc hb => ?_⟩
  have hi := (List.getElem?_eq_some_iff.mp hc).1
  have ha := List.getElem?_eq_getElem (l := p.atoms.val) (i := i) (by omega)
  have hs := List.getElem?_eq_getElem (l := ws) (i := i) (by omega)
  obtain ⟨b', nb, wide⟩ := turn i _ _ ha hs
  obtain ⟨b'', eb, nb'⟩ := narrowed_at made ha hs
  cases Option.some.inj (eb.symm.trans hb)
  cases nb.unique nb'
  exact wide c hc

/-- A regular pattern as long as one with an ID at some place has an ID there too. -/
theorem regular_id {p p' : domain.Pattern} (reg : Regular p) (reg' : Regular p') (len : p.atoms.val.length = p'.atoms.val.length) {i : Nat} {v : Str}
    (at_ : p.atoms.val[i]? = some (.Id v)) : i % 2 = 1 ∧ ∃ u, p'.atoms.val[i]? = some (.Id u) := by
  have odd : ¬ i % 2 = 0 := fun e => by
    have := reg.turns i _ at_; rw [ite_eq_left e] at this; obtain ⟨_, bad⟩ := this; cases bad
  have hi := (List.getElem?_eq_some_iff.mp at_).1
  have here := reg'.turns i _ (List.getElem?_eq_getElem (by omega))
  rw [ite_eq_right odd] at here
  obtain ⟨u, e⟩ := here
  exact ⟨by omega, u, by rw [List.getElem?_eq_getElem (by omega), e]⟩

/-- **A range the server is left with came from a pattern the client also widened.** -/
theorem fits_client {p' q : domain.Pattern} (t : Tracks cs ss cg sg) (reg : Regular p) (reg' : Regular p') (mc : Masked cs cg wc) (ms : Masked ss sg ws)
    (h : Widens wc cg wild p r) (g : Widens ws sg wild p' q) : ∃ r', Widens wc cg wild p' r' := by
  obtain ⟨vars, gaps, narrow⟩ := h
  obtain ⟨own, gaps', narrow'⟩ := g
  have lens := Narrowed.lengths narrow
  have lens' := Narrowed.lengths narrow'
  have lm := ms.1
  have lc := mc.1
  have lt := t.len
  have len : p.atoms.val.length = p'.atoms.val.length := by omega
  obtain ⟨vars', made⟩ := gap_make (atoms := p'.atoms.val) (gaps := cg) fun i m => by
    obtain ⟨v, _, e⟩ := (gap_vars gaps).1 i m; exact (regular_id reg reg' len e).2
  obtain ⟨qs, out⟩ := narrowed_make (wild := wild ++ vars') (ps := p'.atoms.val) (ss := wc) (by omega) fun i a s ha hs => by
    by_cases gap : i ∈ cg.map UScalar.val
    · have e := mc.in_ hs gap; subst e
      obtain ⟨j, mj, ej⟩ := List.mem_map.mp gap
      obtain ⟨u, mu, eu⟩ := (gap_vars made).1 j mj
      rw [ej, ha] at eu; cases eu
      exact ⟨_, .openId (List.mem_append_right _ mu)⟩
    · obtain ⟨no, eq⟩ := t.same i gap
      have hi := (List.getElem?_eq_some_iff.mp ha).1
      have hw := List.getElem?_eq_getElem (l := ws) (i := i) (by omega)
      obtain ⟨e, _⟩ := ms.out hw no
      obtain ⟨e', _⟩ := mc.out hs gap
      obtain ⟨c, _, one⟩ := narrowed_at narrow' ha hw
      rw [show ws[i] = s from Option.some.inj (e.symm.trans (eq.symm.trans e'))] at one
      cases one with
      | @openId v m =>
        refine ⟨_, .openId (List.mem_append_left _ ?_)⟩
        rcases List.mem_append.mp m with m | m
        · exact m
        · obtain ⟨j, mj, ej⟩ := (gap_vars gaps').2 v m
          exact (no (reg'.once i j.val v ha ej ▸ mem_gap.mpr mj)).elim
      | literal ne seg => exact ⟨_, .literal ne seg⟩
      | id ne seg => exact ⟨_, .id ne seg⟩
  exact ⟨⟨⟨qs, by rw [(Narrowed.lengths out).2]; exact p'.atoms.bound⟩⟩, vars', made, out⟩
end

/-! ## Where the resolved name sits -/

theorem ordinary_free {s : Str} (h : Ordinary s) : Slash ∉ NameFields.octets s := by
  rcases h with rfl | seg
  · decide
  · exact fun m => (seg.2.2.2.2 _ m).2.1 rfl

theorem spelled_parts {ss : List Str} (some_ : ss ≠ []) (ord : ∀ s ∈ ss, Ordinary s) : (spelling ss).splitOn Slash = ss.map NameFields.octets :=
  List.splitOn_intercalate Slash (by simpa only [List.forall_mem_map] using fun s m => ordinary_free (ord s m)) (by simpa using some_)

theorem ordinary_some {s : Str} (h : Ordinary s) : s.bytes.val ≠ [] := by
  rcases h with rfl | seg
  · decide
  · exact seg.1

theorem spelled_some {ss : List Str} (some_ : ss ≠ []) (ord : ∀ s ∈ ss, Ordinary s) : spelling ss ≠ [] := by
  cases ss with
  | nil => exact (some_ rfl).elim
  | cons s ss =>
    rw [spelling_cons]
    exact fun e => ordinary_some (ord s List.mem_cons_self) (List.append_eq_nil_iff.mp e).1

/-- What a name realizes, it binds. -/
theorem binds_of {p : domain.Pattern} {n : name.Name} (cn : Canonical n) (real : Realizes p (Region.namePath n)) : Binds p n :=
  ⟨((Hierarchy.reaches_with_valid_ids_iff_realizes p n).mpr ⟨_, real, List.prefix_rfl, ProjectionMeaning.path_bounded cn⟩).1,
    by simpa [Region.namePath] using real.1.symm⟩

/-- Written out in full, a narrowed pattern is realized by the text. -/
theorem narrowed_realizes {wild p ss q} (h : Narrows wild p ss q) (text : ∀ s ∈ ss, Utf8Valid s.bytes.val) (plain : Dash ∉ ss) :
    Realizes p (ss.map NameFields.octets) ∧ Realizes q (ss.map NameFields.octets) := by
  have lens := Narrowed.lengths h
  have each : ∀ (i : Nat) (hp : i < p.atoms.val.length) (hq : i < q.atoms.val.length) (hs : i < ss.length),
      Describes p.atoms.val[i] ss[i].bytes.val ∧ Describes q.atoms.val[i] ss[i].bytes.val := fun i hp hq hs => by
    obtain ⟨c, hc, one⟩ := narrowed_at h (List.getElem?_eq_getElem hp) (List.getElem?_eq_getElem hs)
    cases Option.some.inj ((List.getElem?_eq_getElem hq).symm.trans hc)
    have mem := List.getElem_mem hs
    generalize ss[i] = s at one mem
    generalize p.atoms.val[i] = a at one
    generalize q.atoms.val[i] = c at one
    cases one with
    | openId _ => exact (plain mem).elim
    | literal _ seg => exact ⟨rfl, rfl⟩
    | id _ seg => exact ⟨⟨seg, text s mem⟩, rfl⟩
  exact ⟨⟨by simpa using lens.1, fun i hp hs => by simpa [NameFields.octets] using (each i hp (by omega) (by simpa using hs)).1⟩,
    ⟨by simp; omega, fun i hq hs => by simpa [NameFields.octets] using (each i (by omega) hq (by simpa using hs)).2⟩⟩

/-- **Where a name lands** once some declared pattern fits its text: it is that name, or a
    wildcard spelled by the same text. -/
theorem located_fits {b : descriptor.Binding} {p q ss a} (mem : p ∈ b.patterns.val) (short : p.atoms.val.length ≤ 256) (some_ : ss ≠ [])
    (ord : ∀ s ∈ ss, Ordinary s) (text : ∀ s ∈ ss, Utf8Valid s.bytes.val) (size : (spelling ss).length ≤ 65536)
    (h : Narrows b.wildcard_variables.val p ss q) (loc : PlanPlaces.Located b (spelling ss) a) :
    (∃ n, a = .Concrete n ∧ Canonical n ∧ n.segments.val = ss ∧ Dash ∉ ss ∧ Realizes p (Region.namePath n) ∧ Realizes q (Region.namePath n)) ∨
    (∃ q' p', a = .Wildcard q' ∧ p' ∈ b.patterns.val ∧ Narrows b.wildcard_variables.val p' ss q' ∧ Dash ∈ ss) := by
  have lens := Narrowed.lengths h
  have parts := spelled_parts some_ ord
  unfold PlanPlaces.Located at loc
  rw [ite_eq_right (Nat.not_lt.mpr size), ite_eq_right (spelled_some some_ ord)] at loc
  by_cases dash : Dash ∈ ss
  · refine .inr ?_
    have none_ : ¬ ∃ n, Spells (spelling ss) n := by
      rintro ⟨n, sp⟩
      have all := (NameParse.spells_iff_fields.mp sp).2.2.2.2.2
      rw [parts] at all
      exact dash_invalid (all _ (List.mem_map.mpr ⟨_, dash, rfl⟩))
    rw [ite_eq_right none_] at loc
    obtain ⟨parts', ⟨split, _⟩, range⟩ := loc
    have same : parts' = ss := (List.map_inj_right (fun _ _ => NameParse.str_ext)).mp (split.trans parts)
    subst same
    rcases range with ⟨p', q', first, narrow, rfl⟩ | ⟨_, no⟩
    · exact ⟨q', p', rfl, first.mem, narrow, dash⟩
    · exact (no p mem q h).elim
  · refine .inl ?_
    have fits : (spelling ss).length < UScalarTy.Usize.size := Nat.lt_of_le_of_lt size (by decide)
    have few : ss.length ≤ 256 := by omega
    let n0 : name.Name := ⟨⟨⟨spelling ss, fits⟩⟩, ⟨ss, Nat.lt_of_le_of_lt few (by decide)⟩⟩
    have segs : ∀ s ∈ ss, Segment s.bytes.val := fun s m => (ord s m).resolve_left fun e => dash (e ▸ m)
    have whole : Utf8Valid (spelling ss) := by
      obtain ⟨joined, _, eq, valid⟩ := PlanNames.join_exact ⟨ss, Nat.lt_of_le_of_lt few (by decide)⟩ (by
        have := PlanNames.spelling_weight ss
        rw [ite_eq_right some_] at this
        exact Nat.lt_of_le_of_lt (show weight ss ≤ 65537 by omega) (by decide)) text
      exact eq ▸ valid
    have there : Spells (spelling ss) n0 := ⟨size, whole, some_, few, segs, rfl, rfl⟩
    rw [ite_eq_left ⟨n0, there⟩] at loc
    obtain ⟨n, sp, placed⟩ := loc
    have cn : Canonical n := .inr ⟨_, sp⟩
    have own : n = n0 := core.result.Result.Ok.inj (NameParse.Meaning.unique sp there)
    have real := narrowed_realizes h text dash
    have real' : Realizes p (Region.namePath n) ∧ Realizes q (Region.namePath n) := by rw [own]; exact real
    unfold Concrete at placed
    rw [ite_eq_left ⟨p, mem, binds_of cn real'.1⟩] at placed
    exact ⟨n, placed, cn, by rw [own], dash, real'.1, real'.2⟩

/-! ## What covers what -/

/-- A range some name of ordinary size fits. -/
def Fit (q : domain.Pattern) : Prop := Shown q ∧ q.atoms.val.length ≤ 256

theorem Fit.parent {q} (h : Fit q) : Fit (PatternParent q) :=
  ⟨PatternParent.shown h.1, Nat.le_trans (List.length_take_le' ..) h.2⟩

/-- **What the client asked about, `v`, covers what the server decides, `w`.** The client's own
    unresolved and unbound names promise nothing. -/
def Covers (v w : request.Address) : Prop :=
  match v with
  | .Unbound | .Unknown => True
  | .Concrete n => w = .Concrete n
  | .Wildcard q => ∃ q', w = .Wildcard q' ∧ Wider q q' ∧ Wider q' q ∧ Fit q'
  | .Missing rs => match w with
    | .Concrete n => ∃ r ∈ rs.val, Stands r n
    | .Wildcard q => (∃ r ∈ rs.val, Wider r q) ∧ Fit q
    | .Missing qs => qs.val ≠ [] ∧ ∀ q ∈ qs.val, (∃ r ∈ rs.val, Wider r q) ∧ Fit q
    | _ => False

theorem atom_self (a : domain.Atom) : AtomWider a a := by
  cases a with
  | Literal w => rfl
  | Id v => exact fun _ d => d

theorem Wider.self (q : domain.Pattern) : Wider q q := by
  refine wider_of rfl fun i a b x y => ?_
  cases Option.some.inj (x.symm.trans y); exact atom_self a

/-- An address as a plain spelling gives it, or as its parent. -/
def Direct (a : request.Address) : Prop :=
  match a with
  | .Unbound | .Concrete _ => True
  | .Wildcard q => Fit q
  | _ => False

theorem Direct.covers {a} (h : Direct a) : Covers a a := by
  cases a with
  | Unbound => trivial
  | Concrete n => rfl
  | Wildcard q => exact ⟨q, rfl, Wider.self q, Wider.self q, h⟩
  | Missing _ | Unknown => exact h.elim

theorem located_direct {b : descriptor.Binding} {bytes a} (small : SmallBinding b) (h : PlanPlaces.Located b bytes a) : Direct a := by
  have real := PlanAddress.Located.real h
  have concrete {ps n} (h : Concrete ps n a) : Direct a := by unfold Concrete at h; split at h <;> subst h <;> trivial
  unfold PlanPlaces.Located at h
  split at h
  · subst h; trivial
  split at h
  · split at h
    · unfold RootParent at h; split at h <;> subst h <;> trivial
    · subst h; trivial
  split at h
  · obtain ⟨_, _, h⟩ := h; exact concrete h
  · obtain ⟨_, _, ⟨p, q, first, narrow, rfl⟩ | ⟨rfl, _⟩⟩ := h
    · exact ⟨real, by rw [(Narrowed.lengths narrow).2]; exact small.brief p first.mem⟩
    · trivial

theorem targeted_direct {b : descriptor.Binding} {a v} (h : Direct a) (t : Targeted b a v) : Direct v := by
  unfold Targeted at t
  cases target : b.target <;> rw [target] at t <;> dsimp only at t
  · subst t; trivial
  · subst t; exact h
  · subst t; exact h
  obtain ⟨parents, _, proj⟩ := t
  cases a with
  | Missing _ | Unknown => exact h.elim
  | Unbound => cases proj; trivial
  | Concrete n => obtain ⟨_, _, _, c⟩ := proj; unfold Concrete at c; split at c <;> subst c <;> trivial
  | Wildcard q =>
    unfold Projected at proj
    dsimp only at proj
    split at proj <;> subst proj
    · trivial
    · exact Fit.parent h

/-! ## Parents -/

theorem realizes_parent {p : domain.Pattern} {n parent : name.Name} (real : Realizes p (Region.namePath n)) (up : parent.segments.val = above n.segments.val) :
    Realizes (PatternParent p) (Region.namePath parent) := by
  have len : p.atoms.val.length = n.segments.val.length := by simpa [Region.namePath] using real.1
  have path : Region.namePath parent = (Region.namePath n).take ((Region.namePath n).length - if (Region.namePath n).length % 2 = 0 then 2 else 1) := by
    change parent.segments.val.map _ = _
    rw [up]; unfold above; rw [List.map_take]; simp [Region.namePath]
  refine ⟨?_, fun i hp hs => ?_⟩
  · rw [path]; change (above p.atoms.val).length = _
    unfold above; rw [List.length_take, List.length_take, real.1]
  · have hp' : i < p.atoms.val.length := Nat.lt_of_lt_of_le hp (List.length_take_le' ..)
    have e : (PatternParent p).atoms.val[i] = p.atoms.val[i] := List.getElem_take
    have hs' : i < (Region.namePath n).length := by rw [← real.1]; exact hp'
    have e' : (Region.namePath parent)[i] = (Region.namePath n)[i] := by simp only [path, List.getElem_take]
    rw [e, e']; exact real.2 i hp' hs'

/-- Regular patterns that overlap match the same names. -/
theorem overlap_realizes {p q : domain.Pattern} {x} (rp : Regular p) (rq : Regular q) (over : Hierarchy.Overlaps q p) (real : Realizes p x) : Realizes q x := by
  refine ⟨over.1.trans real.1, fun i hq hs => ?_⟩
  have hp : i < p.atoms.val.length := over.1 ▸ hq
  have there := real.2 i hp hs
  have a := rp.turns i _ (List.getElem?_eq_getElem hp)
  have b := rq.turns i _ (List.getElem?_eq_getElem hq)
  split at a <;> rename_i even
  · rw [ite_eq_left even] at b
    obtain ⟨u, eu⟩ := a; obtain ⟨v, ev⟩ := b
    rw [ev, over.2 i hq hp v u ev eu, ← eu]; exact there
  · rw [ite_eq_right even] at b
    obtain ⟨u, eu⟩ := a; obtain ⟨v, ev⟩ := b
    rw [eu] at there; rw [ev]; exact there

/-- A name under a declared pattern keeps a declared parent. -/
theorem parent_named {b : descriptor.Binding} {p n parents w} (small : SmallBinding b) (mem : p ∈ b.patterns.val) (real : Realizes p (Region.namePath n))
    (fold : ParentFold b.patterns.val [] parents) (proj : Projected parents (.Concrete n) w) :
    ∃ parent, w = .Concrete parent ∧ Canonical parent ∧ parent.segments.val = above n.segments.val := by
  obtain ⟨parent, canon, up, placed⟩ := proj
  obtain ⟨q, mq, over⟩ := parents_cover fold p mem (PatternParent p) rfl
  have reg := (small.2 p mem).front (q := PatternParent p) rfl
  have reg' := parents_regular fold (by simp) small.2 q mq
  unfold Concrete at placed
  rw [ite_eq_left ⟨q, mq, binds_of canon (overlap_realizes reg reg' over (realizes_parent real up))⟩] at placed
  exact ⟨parent, placed, canon, up⟩

/-- Two texts alike but for the last segment give the same parent range. -/
theorem parent_alike {w w' p p' cs ss q q'} (h : Narrows w p cs q) (g : Narrows w' p' ss q') (len : cs.length = ss.length)
    (same : ∀ i : Nat, i + 1 < cs.length → cs[i]? = ss[i]?) : Wider (PatternParent q) (PatternParent q') := by
  have lh := Narrowed.lengths h
  have lg := Narrowed.lengths g
  have lens : (above q.atoms.val).length = (above q'.atoms.val).length := by
    unfold above; rw [List.length_take, List.length_take, show q.atoms.val.length = q'.atoms.val.length by omega]
  refine wider_of lens fun i a b x y => ?_
  have hi : i < q.atoms.val.length - if q.atoms.val.length % 2 = 0 then 2 else 1 := by
    have := (List.getElem?_eq_some_iff.mp x).1
    change i < (List.take _ _).length at this
    rw [List.length_take] at this; omega
  have one_ : i + 1 < cs.length := by split at hi <;> omega
  change (List.take _ _)[i]? = _ at x y
  rw [List.getElem?_take, ite_eq_left hi] at x
  rw [List.getElem?_take, ite_eq_left (by rw [show q'.atoms.val.length = q.atoms.val.length by omega]; exact hi)] at y
  obtain ⟨c, hc, one⟩ := narrowed_at h (List.getElem?_eq_getElem (i := i) (by omega)) (List.getElem?_eq_getElem (i := i) (by omega))
  obtain ⟨d, hd, two⟩ := narrowed_at g (List.getElem?_eq_getElem (i := i) (by omega)) (List.getElem?_eq_getElem (i := i) (by omega))
  cases Option.some.inj (hc.symm.trans x)
  cases Option.some.inj (hd.symm.trans y)
  have eq : cs[i] = ss[i] := by
    have := same i one_; rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this; exact Option.some.inj this
  rw [eq] at one
  rcases narrow_left one with ⟨e, v, _, _, rfl⟩ | ⟨ne, _, rfl⟩
  · rcases narrow_left two with ⟨_, u, _, _, rfl⟩ | ⟨ne, _⟩
    · exact fun _ d => d
    · exact (ne e).elim
  · rcases narrow_left two with ⟨e, _⟩ | ⟨_, _, rfl⟩
    · exact (ne e).elim
    · rfl

/-! ## The client's address covers the server's -/

theorem range_from {R : domain.Pattern → domain.Pattern → Prop} {ps qs} (h : RangeList R ps qs) : ∀ q ∈ qs, ∃ p ∈ ps, R p q := by
  induction h with
  | nil => exact fun _ m => absurd m List.not_mem_nil
  | skip _ _ ih => exact fun q m => by obtain ⟨p, mp, r⟩ := ih q m; exact ⟨p, List.mem_cons_of_mem _ mp, r⟩
  | keep r _ ih =>
    intro q m
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_, List.mem_cons_self, r⟩
    · obtain ⟨p, mp, r⟩ := ih q m; exact ⟨p, List.mem_cons_of_mem _ mp, r⟩

theorem range_has {R : domain.Pattern → domain.Pattern → Prop} (one : ∀ p a b, R p a → R p b → a = b) {ps qs} (h : RangeList R ps qs) :
    ∀ p ∈ ps, ∀ q, R p q → q ∈ qs := by
  induction h with
  | nil => exact fun _ m => absurd m List.not_mem_nil
  | skip no _ ih =>
    intro p m q r
    rcases List.mem_cons.mp m with rfl | m
    · exact (no q r).elim
    · exact ih p m q r
  | keep r' _ ih =>
    intro p m q r
    rcases List.mem_cons.mp m with rfl | m
    · rw [one _ _ _ r r']; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih p m q r)

theorem widens_plain {wide wild p q} (h : Widens wide [] wild p q) : Narrows wild p wide q := by
  obtain ⟨vars, gaps, narrow⟩ := h
  cases gaps; simpa using narrow

theorem masked_weight {segs gaps wide} (h : Masked segs gaps wide) (some_ : ∀ s ∈ segs, s.bytes.val ≠ []) : weight wide ≤ weight segs := by
  have each : List.Forall₂ (fun (t s : Str) => t.bytes.val.length ≤ s.bytes.val.length) wide segs := by
    refine PlanPairs.each_of h.1 fun i t s at_ ae => ?_
    by_cases m : i ∈ gaps.map UScalar.val
    · rw [h.in_ at_ m]; exact List.length_pos_iff.mpr (some_ s (List.mem_of_getElem? ae))
    · cases Option.some.inj ((h.out at_ m).1.symm.trans ae); exact Nat.le_refl _
  clear h some_
  induction each with
  | nil => exact Nat.le_refl _
  | cons one _ ih => simp only [PlanNames.weight_cons]; omega

theorem masked_text {segs gaps wide} (h : Masked segs gaps wide) (text : ∀ s ∈ segs, Utf8Valid s.bytes.val) : ∀ s ∈ wide, Utf8Valid s.bytes.val := by
  intro s m
  obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp m
  by_cases m : i ∈ gaps.map UScalar.val
  · rw [h.in_ at_ m]; exact .cons (.ascii (by decide)) .nil
  · exact text s (List.mem_of_getElem? (h.out at_ m).1)

section
variable {b : descriptor.Binding} {cs ss : List Str} {cg sg : List Std.Usize}

theorem covers_exact {b : descriptor.Binding} {a v w} (small : SmallBinding b) {bytes} (loc : PlanPlaces.Located b bytes a)
    (x : Targeted b a v) (y : Targeted b a w) : Covers v w := by
  cases x.unique y
  exact (targeted_direct (located_direct small loc) x).covers

/-- An address is covered with the wildcards the caller wrote still there to see. -/
def Shows (cs : List Str) (v w : request.Address) : Prop := Covers v w ∧ ∀ rs, v = .Missing rs → ∀ q, w = .Wildcard q → Dash ∈ cs

/-- **One resolved name.** -/
theorem covers (small : SmallBinding b) (t : Tracks cs ss cg sg) (gaps : cg ≠ []) (sorted : (sg.map UScalar.val).Pairwise (· < ·))
    (mineText : ∀ s ∈ cs, Utf8Valid s.bytes.val) {x y v w} (hx : Candidate b cs cg true x)
    (hy : if sg = [] then PlanPlaces.Located b (spelling ss) y else Candidate b ss sg false y) (tv : Targeted b x v) (tw : Targeted b y w) : Shows cs v w := by
  by_cases root : b.target = .Root
  · unfold Targeted at tv tw; rw [root] at tv tw
    cases tv; cases tw; exact ⟨rfl, nofun⟩
  -- Dead ends for the client promise nothing.
  have dead (e : x = .Unbound ∨ x = .Unknown) : Shows cs v w := by
    have : v = x := by
      unfold Targeted at tv
      cases target : b.target <;> rw [target] at tv <;> dsimp only at tv
      · exact (root target).elim
      · exact tv
      · exact tv
      · obtain ⟨_, _, proj⟩ := tv
        rcases e with rfl | rfl <;> exact proj
    rw [this]
    rcases e with rfl | rfl <;> exact ⟨trivial, nofun⟩
  rcases hx with ⟨_, _, _, _, _, rfl⟩ | ⟨wc, rs, lc, mc, cands, on⟩
  · exact dead (.inl rfl)
  have mc : Masked cs cg wc := ⟨lc, mc⟩
  unfold OnRanges at on
  by_cases none_ : rs = []
  · rw [ite_eq_left none_, ite_eq_left rfl] at on; exact dead (.inr on)
  rw [ite_eq_right none_] at on
  obtain ⟨r0, mr0⟩ := List.exists_mem_of_ne_nil rs none_
  obtain ⟨p0, mp0, w0⟩ := range_from cands r0 mr0
  have reg0 := small.2 p0 mp0
  have under {i : Nat} (m : i ∈ sg.map UScalar.val) : i ∈ cg.map UScalar.val := Classical.byContradiction fun no => (t.same i no).1 m
  -- Every place of either text is a legal segment or a wildcard.
  have ordS : ∀ s ∈ ss, Ordinary s := fun s m => by
    obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp m
    by_cases gap : i ∈ cg.map UScalar.val
    · exact .inr (t.theirs i gap s at_)
    · have at_c : cs[i]? = some s := (t.same i gap).2.trans at_
      have hi := (List.getElem?_eq_some_iff.mp at_c).1
      obtain ⟨e, o⟩ := mc.out (List.getElem?_eq_getElem (by rw [lc]; exact hi)) gap
      rw [Option.some.inj (at_c.symm.trans e)]; exact o
  have ordC : ∀ s ∈ cs, Ordinary s := fun s m => by
    obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp m
    by_cases gap : i ∈ cg.map UScalar.val
    · exact .inr (t.mine i gap s at_)
    · exact ordS s (List.mem_of_getElem? ((t.same i gap).2.symm.trans at_))
  have dashes : Dash ∈ ss ↔ Dash ∈ cs := by
    constructor <;> intro m <;> obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp m
    · have out : i ∉ cg.map UScalar.val := fun gap => dash_invalid (t.theirs i gap _ at_)
      exact List.mem_of_getElem? ((t.same i out).2.trans at_)
    · have out : i ∉ cg.map UScalar.val := fun gap => dash_invalid (t.mine i gap _ at_)
      exact List.mem_of_getElem? ((t.same i out).2.symm.trans at_)
  have lens0 := Narrowed.lengths w0.choose_spec.2
  have ⟨j0, mj0⟩ := List.exists_mem_of_ne_nil cg gaps
  have ⟨u0, id0⟩ : ∃ u, p0.atoms.val[j0.val]? = some (.Id u) := by
    obtain ⟨_, g, _⟩ := w0; obtain ⟨u, _, e⟩ := (gap_vars g).1 j0 mj0; exact ⟨u, e⟩
  have hj0 : j0.val < cs.length := by have := (List.getElem?_eq_some_iff.mp id0).1; omega
  have someC : cs ≠ [] := by rintro rfl; simp at hj0
  have someS : ss ≠ [] := by rintro rfl; have := t.len; simp at this; exact someC this
  -- The server's own spelling of the name, when nothing it looked for is missing.
  obtain ⟨q0, n0, wide0⟩ := fits_server t.found reg0 mc (Masked.none ordS) w0
  have n0 := widens_plain n0
  have lens1 := Narrowed.lengths n0
  have found {a} (loc : PlanPlaces.Located b (spelling ss) a) :=
    located_fits mp0 reg0.short someS ordS t.text t.size n0 loc
  -- What is left to the server when something is.
  have server : (PlanPlaces.Located b (spelling ss) y ∧ (sg = [] ∨ (ParentProjection b.target ∧ LastOnly ss sg))) ∨
      (¬ (ParentProjection b.target ∧ LastOnly ss sg) ∧ sg ≠ [] ∧ ∃ qs, y = .Missing qs ∧ qs.val ≠ [] ∧ ∀ q ∈ qs.val, (∃ r ∈ rs, Wider r q) ∧ Fit q) := by
    split at hy <;> rename_i sgE
    · exact .inl ⟨hy, .inl sgE⟩
    rcases hy with ⟨i, s, at_, _, bad, _⟩ | ⟨ws, qs, lw, ms, rest, on'⟩
    · exact (bad (ordS s (List.mem_of_getElem? at_))).elim
    have ms : Masked ss sg ws := ⟨lw, ms⟩
    have uniq : ∀ p a c, Widens ws sg b.wildcard_variables.val p a → Widens ws sg b.wildcard_variables.val p c → a = c := fun _ _ _ x y => Widens.unique x y
    obtain ⟨q1, fit1, _⟩ := fits_server t reg0 mc ms w0
    have m1 := range_has uniq rest p0 mp0 q1 fit1
    have ne : qs ≠ [] := by rintro rfl; cases m1
    unfold OnRanges at on'
    rw [ite_eq_right ne] at on'
    split at on' <;> rename_i last
    · exact .inl ⟨on', .inr last⟩
    obtain ⟨out, ey, eq⟩ := on'
    refine .inr ⟨last, sgE, out, ey, eq ▸ ne, fun q mq => ?_⟩
    rw [eq] at mq
    obtain ⟨p', mp', fit'⟩ := range_from rest q mq
    have reg' := small.2 p' mp'
    obtain ⟨r', back⟩ := fits_client t reg0 reg' mc ms w0 fit'
    obtain ⟨q'', fit'', wide⟩ := fits_server t reg' mc ms back
    cases uniq _ _ _ fit' fit''
    refine ⟨⟨r', range_has (R := fun p q => Widens wc cg b.wildcard_variables.val p q) (fun _ _ _ x y => Widens.unique x y) cands p' mp' r' back, wide⟩, ?_, ?_⟩
    · obtain ⟨_, _, narrow⟩ := fit'
      refine PlanNames.narrowed_shown narrow (masked_text ms t.text) (Nat.le_trans (masked_weight ms fun s m => ordinary_some (ordS s m)) ?_)
      have := PlanNames.spelling_weight ss
      have := t.size
      rw [ite_eq_right someS] at *; omega
    · obtain ⟨_, _, narrow⟩ := fit'
      rw [(Narrowed.lengths narrow).2]; exact reg'.short
  have lenAt {w p ss q} (h : Narrows w p ss q) : q.atoms.val.length = ss.length := by have := Narrowed.lengths h; omega
  -- A wildcard still open leaves its parent a pattern of its own.
  have deep : Dash ∈ cs → 4 ≤ cs.length := fun m => by
    obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp m
    have out : i ∉ cg.map UScalar.val := fun gap => dash_invalid (t.mine i gap _ at_)
    have at_s : ss[i]? = some Dash := (t.same i out).2.symm.trans at_
    have hi := (List.getElem?_eq_some_iff.mp at_).1
    obtain ⟨c, _, one⟩ := narrowed_at n0 (List.getElem?_eq_getElem (i := i) (by omega)) at_s
    have oddI : i % 2 = 1 := by
      rcases narrow_left one with ⟨_, u, e, _, _⟩ | ⟨ne, _⟩
      · exact (regular_id reg0 reg0 rfl (by rw [List.getElem?_eq_getElem (by omega), e])).1
      · exact (ne rfl).elim
    have oddJ := (regular_id reg0 reg0 rfl id0).1
    have ne : i ≠ j0.val := fun e => out (e ▸ mem_gap.mpr mj0)
    omega
  have parentSome {q : domain.Pattern} (len : 4 ≤ q.atoms.val.length) : (PatternParent q).atoms.val ≠ [] := fun e => by
    have := congrArg List.length e
    change (above q.atoms.val).length = 0 at this
    unfold above at this; rw [List.length_take] at this; split at this <;> omega
  split at on <;> rename_i last
  · -- Only the last segment is in doubt, and only its parent is asked about.
    obtain ⟨⟨isParent, i, only, end_⟩⟩ := And.intro last trivial
    have loc : PlanPlaces.Located b (spelling ss) y := by
      rcases server with ⟨loc, _⟩ | ⟨no, some_, _⟩
      · exact loc
      · refine (no ⟨isParent, i, ?_, by rw [← t.len]; exact end_⟩).elim
        have all : ∀ k ∈ sg, k = i := fun k m => by
          have := mem_gap.mp (under (mem_gap.mpr m)); rw [only] at this; exact List.mem_singleton.mp this
        cases sg with
        | nil => exact (some_ rfl).elim
        | cons k rest =>
          cases rest with
          | nil => rw [all k List.mem_cons_self]
          | cons l rest =>
            have e1 := all k List.mem_cons_self
            have e2 := all l (List.mem_cons_of_mem _ List.mem_cons_self)
            have := (List.pairwise_cons.mp sorted).1 l.val (by simp)
            rw [e1, e2] at this
            exact (Nat.lt_irrefl _ this).elim
    by_cases big : 65536 < (spelling cs).length
    · unfold PlanPlaces.Located at on; rw [ite_eq_left big] at on; exact dead (.inl on)
    have same : ∀ k : Nat, k + 1 < cs.length → cs[k]? = ss[k]? := fun k hk => by
      refine (t.same k ?_).2
      rw [only]; simp; omega
    have self : Tracks cs cs cg [] := ⟨rfl, fun _ _ => ⟨by simp, rfl⟩, t.mine, t.mine, mineText, Nat.le_of_not_lt big⟩
    obtain ⟨qc, nc, _⟩ := fits_server self reg0 mc (Masked.none ordC) w0
    have nc := widens_plain nc
    cases target : b.target with
    | Root | Resource _ | Parent _ => rw [target] at isParent; exact isParent.elim
    | ParentOf _ =>
    unfold Targeted at tv tw; rw [target] at tv tw; dsimp only at tv tw
    obtain ⟨ps, fold, projV⟩ := tv
    obtain ⟨ps', fold', projW⟩ := tw
    rcases located_fits mp0 reg0.short someC ordC mineText (Nat.le_of_not_lt big) nc on with ⟨n, rfl, cn, segs, plain, real, _⟩ | ⟨q, p, rfl, mp, narrow, dash⟩
    · rcases found loc with ⟨n', rfl, cn', segs', _, real', _⟩ | ⟨_, _, _, _, _, dash⟩
      · obtain ⟨pv, rfl, cv, upV⟩ := parent_named small mp0 real fold projV
        obtain ⟨pw, rfl, cw, upW⟩ := parent_named small mp0 real' fold' projW
        have : pv = pw := (NameBytes.components_equal cv cw).mp (by
          rw [upV, upW, segs, segs']
          unfold above
          rw [t.len]
          have some_ : 1 ≤ if ss.length % 2 = 0 then 2 else 1 := by split <;> omega
          generalize (if ss.length % 2 = 0 then 2 else 1) = d at some_
          refine List.ext_getElem? fun k => ?_
          rw [List.getElem?_take, List.getElem?_take]
          by_cases hk : k < ss.length - d
          · rw [ite_eq_left hk, ite_eq_left hk]; exact same k (by rw [t.len]; omega)
          · rw [ite_eq_right hk, ite_eq_right hk])
        subst this
        exact ⟨rfl, nofun⟩
      · exact (plain (dashes.mp dash)).elim
    · rcases found loc with ⟨_, _, _, _, plain, _⟩ | ⟨q', p', rfl, mp', narrow', _⟩
      · exact (plain (dashes.mpr dash)).elim
      · have wideQ := deep dash
        have eqLen := t.len
        have lq := lenAt narrow
        have lq' := lenAt narrow'
        unfold Projected at projV projW
        dsimp only at projV projW
        rw [ite_eq_right (parentSome (by omega))] at projV projW
        subst projV; subst projW
        refine ⟨⟨_, rfl, parent_alike narrow narrow' eqLen same, parent_alike narrow' narrow eqLen.symm fun k hk => (same k (by omega)).symm, ?_⟩, nofun⟩
        exact Fit.parent (located_direct small loc)
  · -- Any other doubt leaves a range.
    obtain ⟨out, rfl, eq⟩ := on
    have cover : (∃ n, y = .Concrete n ∧ Canonical n ∧ Realizes p0 (Region.namePath n) ∧ Stands r0 n) ∨ (∃ q, y = .Wildcard q ∧ Wider r0 q ∧ Fit q ∧ Dash ∈ cs ∧ q.atoms.val.length = cs.length) ∨
        ∃ qs, y = .Missing qs ∧ qs.val ≠ [] ∧ ∀ q ∈ qs.val, (∃ r ∈ rs, Wider r q) ∧ Fit q := by
      rcases server with ⟨loc, _⟩ | ⟨_, _, rest⟩
      · rcases found loc with ⟨n, rfl, cn, _, _, realP, realQ⟩ | ⟨q, p, rfl, _, narrow, dash⟩
        · exact .inl ⟨n, rfl, cn, realP, cn, wide0.realizes realQ⟩
        · exact .inr (.inl ⟨q, rfl, narrows_alike n0 narrow wide0, located_direct small loc, dashes.mp dash, by rw [lenAt narrow, t.len]⟩)
      · exact .inr (.inr rest)
    have plain (e : v = .Missing out ∧ w = y) : Shows cs v w := by
      obtain ⟨rfl, rfl⟩ := e
      rcases cover with ⟨n, rfl, _, _, st⟩ | ⟨q, rfl, wide, fit, dash, _⟩ | ⟨qs, rfl, some_, all⟩
      · exact ⟨⟨r0, eq ▸ mr0, st⟩, fun _ _ _ e => by cases e⟩
      · exact ⟨⟨⟨r0, eq ▸ mr0, wide⟩, fit⟩, fun _ _ _ _ => dash⟩
      · exact ⟨⟨some_, eq ▸ all⟩, fun _ _ _ e => by cases e⟩
    unfold Targeted at tv tw
    cases target : b.target <;> rw [target] at tv tw <;> dsimp only at tv tw
    · exact (root target).elim
    · exact plain ⟨tv, tw⟩
    · exact plain ⟨tv, tw⟩
    obtain ⟨ps, fold, projV⟩ := tv
    obtain ⟨ps', fold', projW⟩ := tw
    obtain ⟨ups, rfl, eqU⟩ := projV
    have up0 : PatternParent r0 ∈ ups.val := by rw [eqU, eq]; exact List.mem_map.mpr ⟨r0, mr0, rfl⟩
    rcases cover with ⟨n, rfl, _, real, st⟩ | ⟨q, rfl, wide, fit, dash, len⟩ | ⟨qs, rfl, some_, all⟩
    · obtain ⟨parent, rfl, canon, up⟩ := parent_named small mp0 real fold' projW
      exact ⟨⟨_, up0, canon, realizes_parent st.2 up⟩, fun _ _ _ e => by cases e⟩
    · have := deep dash
      unfold Projected at projW
      dsimp only at projW
      rw [ite_eq_right (parentSome (by omega))] at projW
      subst projW
      exact ⟨⟨⟨_, up0, wide.parent⟩, fit.parent⟩, fun _ _ _ _ => dash⟩
    · obtain ⟨downs, rfl, eqD⟩ := projW
      refine ⟨⟨by rw [eqD]; simpa using some_, fun q mq => ?_⟩, fun _ _ _ e => by cases e⟩
      rw [eqD] at mq
      obtain ⟨q', mq', rfl⟩ := List.mem_map.mp mq
      obtain ⟨⟨r, mr, wide⟩, fit⟩ := all q' mq'
      exact ⟨⟨_, by rw [eqU, eq]; exact List.mem_map.mpr ⟨r, mr, rfl⟩, wide.parent⟩, fit.parent⟩
end

/-! ## From the text of a name to its address -/

open RequestAddress (Routed EmptyAliases IsAdvisory ResolvedName)
open PlanNames (Targets VerifiedEffect AdvisoryEffect advisory_shown)
open Binder (AddressRead)

theorem canonical_plain {n : name.Name} (h : Canonical n) : Dash ∉ n.segments.val :=
  fun m => dash_invalid ((NameBytes.limits h).2.2.2 _ m).1

/-- What one step of a resolution may do: nothing, or follow one alias of the list. -/
theorem step_effect {aliases written prior out} (h : PlanNames.Step aliases written prior out) : out = prior ∨
    match aliases with
    | .Verified entries => ∃ a ∈ entries.val, VerifiedEffect prior out (some a)
    | .Advisory hints => ∃ a ∈ hints.val, AdvisoryEffect prior out (some a) := by
  unfold PlanNames.Step at h
  cases aliases with
  | Verified entries =>
    dsimp only at h ⊢
    obtain ⟨_ | a, first, effect⟩ := h
    · exact .inl effect
    · exact .inr ⟨a, Scan.First.mem (P := fun a => PlanNames.Matches (Alias.Spelling a) written prior.segments.val) first, effect⟩
  | Advisory hints =>
    dsimp only at h ⊢
    split at h
    · exact .inl h
    · obtain ⟨_ | a, first, effect⟩ := h
      · exact .inl effect
      · exact .inr ⟨a, Scan.First.mem (P := fun h => PlanNames.Matches (PlanNames.HintName h) written prior.segments.val) first, effect⟩

/-- No alias puts a `-` in a name that was written without one. -/
theorem resolved_dash {aliases parts r} (targets : Targets aliases) (h : Resolved aliases parts r) (m : Dash ∈ r.segments.val) : Dash ∈ parts := by
  induction h with
  | initial => cases m
  | @next written s prior appended known out _ eq _ step ih =>
    have keep (m : Dash ∈ appended.val) : Dash ∈ written ++ [s] := by
      rw [eq] at m
      rcases List.mem_append.mp m with m | m
      · exact List.mem_append_left _ (ih m)
      · exact List.mem_append_right _ m
    rcases step_effect step with same | effect
    · rw [same] at m; exact keep m
    cases aliases with
    | Verified entries =>
      obtain ⟨a, ma, effect⟩ := effect
      cases a with
      | Resolved n t v =>
        have path := effect.path
        split at path
        · exact (canonical_plain (targets n t v ma) (path.1 ▸ m)).elim
        · rw [path.1] at m; exact keep m
      | Missing n => rw [effect.segments] at m; exact keep m
    | Advisory hints =>
      obtain ⟨a, ma, effect⟩ := effect
      cases a with
      | Resolved n t => exact (canonical_plain (targets n t ma) (effect.1.1 ▸ m)).elim
      | InPlace n => rw [effect.1.1] at m; exact keep m
      | Unknown n => rw [effect.1.1] at m; exact keep m

/-- With no aliases a name is what was written. -/
theorem resolved_plain {aliases parts r} (none_ : EmptyAliases aliases) (h : Resolved aliases parts r) :
    r.segments.val = parts ∧ r.missing.val = [] ∧ r.unknown = false := by
  induction h with
  | initial => exact ⟨rfl, rfl, rfl⟩
  | @next written s prior appended known out _ eq _ step ih =>
    rcases step_effect step with same | effect
    · rw [same]; exact ⟨by change appended.val = _; rw [eq, ih.1], ih.2⟩
    · cases aliases with
      | Verified entries => obtain ⟨a, ma, _⟩ := effect; rw [show entries.val = [] from none_] at ma; cases ma
      | Advisory hints => obtain ⟨a, ma, _⟩ := effect; rw [show hints.val = [] from none_] at ma; cases ma

/-- A server always learns what became of a name it looked up. -/
theorem verified_known {entries parts r} (h : Resolved (.Verified entries) parts r) : r.unknown = false := by
  induction h with
  | initial => rfl
  | next _ _ _ step ih =>
    rcases step_effect step with same | ⟨a, _, effect⟩
    · rw [same]; exact ih
    · cases a with
      | Resolved _ _ _ => exact effect.unknown.trans ih
      | Missing _ => exact effect.unknown.trans ih

/-- §4.3. The name as the caller may know it. -/
def Veils (r : alias.Resolution) : alias.Resolution := {r with segments := r.known, missing := r.open}

/-- §4.3. The name as the server goes on with it. Once a lookup misses, that is the name as the caller may know it. -/
def Serves (r : alias.Resolution) : alias.Resolution :=
  if r.open.val = [] ∨ r.missing.val = [] then r else Veils r

theorem Serves.found {r} (h : r.missing.val = []) : Serves r = r := by simp [Serves, h]
theorem Serves.shown {r} (h : r.open.val = []) : Serves r = r := by simp [Serves, h]
theorem Serves.unknown (r) : (Serves r).unknown = r.unknown := by unfold Serves; split <;> rfl

/-- Where the name leads. A target that the binding cannot hold may be answered like a name that found nothing. If the
    caller may not learn that the name led somewhere, the answer also keeps what the name says without it. -/
structure Answers (b : descriptor.Binding) (aliases : alias.Aliases) (r : alias.Resolution) (out : request.Located) : Prop where
  leads : Routed b aliases (Serves r) out.address ∨ r.open.val ≠ [] ∧ r.missing.val = [] ∧ PlanPlaces.Located b (spelling r.segments.val) .Unbound
  veiled : ∀ a, out.hidden = some a → r.open.val ≠ [] ∧ PlanPlaces.Located b (spelling r.segments.val) out.address ∧ Routed b aliases (Veils r) a

theorem Answers.settled {b aliases parts r out} (res : Resolved aliases parts r) (h : RequestAddress.Settles b aliases r out) :
    Answers b aliases r out := by
  unfold RequestAddress.Settles at h
  split at h <;> rename_i shut
  · exact ⟨.inl (by rw [Serves.shown shut]; exact h.2.2.2), fun a e => by rw [h.1] at e; cases e⟩
  cases aliases with
  | Advisory hints => exact (shut (advisory_shown res)).elim
  | Verified entries =>
    have known := verified_known res
    obtain ⟨absent, cand, _, law⟩ := h
    have veiled : Routed b (.Verified entries) (Veils r) absent := by
      unfold Routed Veils
      rw [ite_eq_right (by simp [known])]
      simp only [shut, ite_false, IsAdvisory]
      exact cand
    split at law <;> rename_i miss
    · obtain ⟨found, loc, law⟩ := law
      split at law <;> rename_i lost
      · exact ⟨.inr ⟨shut, miss, lost ▸ loc⟩, fun a e => by rw [law.2.1] at e; cases e⟩
      · refine ⟨.inl ?_, fun a e => ?_⟩
        · rw [Serves.found miss, law.1]
          unfold Routed
          rw [ite_eq_right (by rw [known]; exact Bool.noConfusion), ite_eq_left miss]
          exact loc
        · rw [law.2.1] at e; cases e
          exact ⟨shut, law.1 ▸ loc, veiled⟩
    · refine ⟨.inl ?_, fun a e => by rw [law.2.1] at e; cases e⟩
      rw [law.1, show Serves r = Veils r by simp [Serves, shut, miss]]
      exact veiled

theorem deep_unbound {b : descriptor.Binding} {bytes : List Std.U8} {parts : List Str} {a} (small : SmallBinding b) (split : parts.map NameFields.octets = bytes.splitOn Slash)
    (deep : 256 < parts.length) (loc : PlanPlaces.Located b bytes a) : a = .Unbound := by
  unfold PlanPlaces.Located at loc
  split at loc
  · exact loc
  split at loc <;> rename_i empty
  · subst empty; have := congrArg List.length split; simp at this; omega
  split at loc
  · obtain ⟨n, sp, _⟩ := loc
    have few := (NameParse.spells_iff_fields.mp sp).2.2.2.2.1
    rw [← split, List.length_map] at few; omega
  · obtain ⟨parts', ⟨split', _⟩, ⟨p, q, first, narrow, _⟩ | ⟨e, _⟩⟩ := loc
    · have := congrArg List.length (split'.trans split.symm)
      simp only [List.length_map] at this
      have := (Narrowed.lengths narrow).1
      have := small.brief p first.mem
      omega
    · exact e

/-- Names in the text, with the open places in order. -/
structure Readable (r : alias.Resolution) : Prop where
  text : ∀ t ∈ r.segments.val, Utf8Valid t.bytes.val
  sorted : (r.missing.val.map UScalar.val).Pairwise (· < ·)

theorem Readable.serves {r} (a : Readable r) (b : Readable (Veils r)) : Readable (Serves r) := by unfold Serves; split <;> assumption

/-- One name's address, by way of the parts it was written in, whether or not any alias was given. -/
theorem read_parts {b : descriptor.Binding} {s : Str} {aliases x} (small : SmallBinding b) (valid : Utf8Valid s.bytes.val) (targets : Targets aliases)
    (fits : s.bytes.val.length ≤ 65536) (h : AddressRead b s aliases x) :
    ∃ parts : List Str, parts.map NameFields.octets = s.bytes.val.splitOn Slash ∧ (256 < parts.length ∧ x.address = .Unbound ∧ x.hidden = none ∨
      parts.length ≤ 256 ∧ ∃ r, Resolved aliases parts r ∧ Readable r ∧ Readable (Veils r) ∧ Answers b aliases r x) := by
  obtain ⟨parts, _, bytes, wt, utf8⟩ := PlanNames.parts_exact s valid fits
  refine ⟨parts.val, bytes, ?_⟩
  by_cases deep : 256 < parts.val.length
  · refine .inl ⟨deep, ?_⟩
    change ResolvedName b s.bytes.val aliases x at h
    unfold ResolvedName at h
    split at h
    · exact ⟨deep_unbound small bytes deep h.2.2.2, h.2.1⟩
    · obtain ⟨parts', bytes', h⟩ := h
      cases (List.map_inj_right (fun _ _ => NameParse.str_ext)).mp (bytes'.trans bytes.symm)
      rw [ite_eq_left deep] at h; exact ⟨h.2.2.2, h.2.1⟩
  refine .inr ⟨Nat.le_of_not_gt deep, ?_⟩
  obtain ⟨r, _, res, bounds⟩ := PlanNames.resolve_exact aliases targets parts (by omega) (Nat.le_of_not_gt deep) utf8
  refine ⟨r, res, ⟨bounds.found.utf8, bounds.found.ordered⟩, ⟨bounds.shown.utf8, bounds.shown.ordered⟩, ?_⟩
  change ResolvedName b s.bytes.val aliases x at h
  unfold ResolvedName at h
  split at h <;> rename_i direct
  · obtain ⟨segs, gaps, known⟩ := resolved_plain (direct.resolve_right (Nat.not_lt.mpr fits)) res
    refine ⟨.inl ?_, fun a e => by rw [h.2.1] at e; cases e⟩
    rw [Serves.found gaps]
    unfold Routed
    rw [ite_eq_right (by rw [known]; exact Bool.noConfusion), ite_eq_left gaps, segs]
    have : spelling parts.val = s.bytes.val := by unfold spelling; rw [bytes]; exact List.intercalate_splitOn Slash
    rw [this]; exact h.2.2.2
  · obtain ⟨parts', bytes', h⟩ := h
    cases (List.map_inj_right (fun _ _ => NameParse.str_ext)).mp (bytes'.trans bytes.symm)
    rw [ite_eq_right deep] at h
    obtain ⟨r', res', settled⟩ := h
    cases res.unique res'; exact .settled res settled

/-- The server's resolution `s` keeps what the client's `c` told of the same name: the two
    differ only at places the client was told are open, and both put an ID there. -/
structure Keeps (c s : alias.Resolution) : Prop where
  len : c.segments.val.length = s.segments.val.length
  same : ∀ i : Nat, i ∉ c.missing.val.map UScalar.val → i ∉ s.missing.val.map UScalar.val ∧ c.segments.val[i]? = s.segments.val[i]?
  mine : ∀ i ∈ c.missing.val.map UScalar.val, ∀ t : Str, c.segments.val[i]? = some t → Segment t.bytes.val
  theirs : ∀ i ∈ c.missing.val.map UScalar.val, ∀ t : Str, s.segments.val[i]? = some t → Segment t.bytes.val
  size : c.missing.val ≠ [] → (spelling s.segments.val).length ≤ 65536

/-- The hints told the client nothing about this name that the server's aliases contradict, nor
    anything that is false of the name as the caller may know it. -/
def Agreeing (hints : Slice alias.AliasHint) (aliases : Slice alias.Alias) (s : Str) : Prop :=
  ∀ parts : List Str, parts.map NameFields.octets = s.bytes.val.splitOn Slash → parts.length ≤ 256 →
    ∀ c r, Resolved (.Advisory hints) parts c → Resolved (.Verified aliases) parts r → c.unknown = false →
      Keeps c (Serves r) ∧ (r.open.val ≠ [] → Keeps c (Veils r))

/-- The client's address covers the server's, and where the client was left a range the server
    finds a wildcard only if the caller wrote one. -/
def Over (s : Str) (v w : request.Address) : Prop :=
  Covers v w ∧ ∀ rs, v = .Missing rs → ∀ q, w = .Wildcard q → Dash.bytes.val ∈ s.bytes.val.splitOn Slash

/-- The same, and where the caller may not learn that the name led somewhere, the client's address covers what the
    name says without it too. -/
def Near (s : Str) (v w : request.Address) (h : Option request.Address) : Prop :=
  Over s v w ∧ ∀ a, h = some a → (∀ qs, w ≠ .Missing qs) ∧ Over s v a

theorem Near.shown {s v w} (h : Over s v w) : Near s v w none := ⟨h, nofun⟩

/-- A client that covers even a name nothing holds promised nothing, so it covers any answer. -/
theorem Shows.lost {b : descriptor.Binding} {cs x y v w} (h : ∀ w', Targeted b .Unbound w' → Shows cs v w')
    (tv : Targeted b x v) (tw : Targeted b y w) : Shows cs v w := by
  have dead {w'} (none_ : w' = .Unbound) (s : Shows cs v w') : Shows cs v w := by
    subst none_
    have cover := s.1
    cases v with
    | Unbound | Unknown => exact ⟨trivial, nofun⟩
    | Concrete n => cases (show request.Address.Unbound = .Concrete n from cover)
    | Wildcard q => obtain ⟨_, bad, _⟩ := (show ∃ q', request.Address.Unbound = .Wildcard q' ∧ _ from cover); cases bad
    | Missing rs => exact (show False from cover).elim
  unfold Targeted at h tv tw
  cases target : b.target <;> rw [target] at tv tw <;> simp only [target] at h
  · cases tv; cases tw; exact ⟨rfl, nofun⟩
  · exact dead rfl (h _ rfl)
  · exact dead rfl (h _ rfl)
  · obtain ⟨ps, fold, _⟩ := tw
    exact dead rfl (h .Unbound ⟨ps, fold, rfl⟩)

/-- **The two sides' views of every name a call may supply.** -/
theorem views {hints : Slice alias.AliasHint} {aliases : Slice alias.Alias} (mine : Targets (.Advisory hints)) (theirs : Targets (.Verified aliases)) :
    PlanPairs.Views False Near (fun s => Utf8Valid s.bytes.val ∧ Agreeing hints aliases s) (.Advisory hints) (.Verified aliases) := by
  refine ⟨nofun, fun _ => .shown ⟨trivial, nofun⟩, fun _ h only => ⟨⟨rfl, nofun⟩, fun a e => ?_⟩, ?_⟩
  · cases only a e; exact ⟨nofun, rfl, nofun⟩
  rintro b small s ⟨valid, agree⟩ x y hx hy v w h tv tw th
  have exact_ {bytes} (lx : PlanPlaces.Located b bytes x.address) (ly : PlanPlaces.Located b bytes y.address) : Over s v w := by
    have one := lx.unique ly
    rw [← one] at tw
    refine ⟨covers_exact small lx tv tw, fun rs e => ?_⟩
    have := targeted_direct (located_direct small lx) tv
    rw [e] at this; exact this.elim
  have open_ (seen : y.hidden = none) (o : Over s v w) : Near s v w h := by
    rw [seen] at th; cases th; exact .shown o
  by_cases long : 65536 < s.bytes.val.length
  · change ResolvedName b s.bytes.val _ x at hx
    change ResolvedName b s.bytes.val _ y at hy
    unfold ResolvedName at hx hy
    rw [ite_eq_left (.inr long)] at hx hy
    exact open_ hy.2.1 (exact_ hx.2.2.2 hy.2.2.2)
  obtain ⟨parts, bytes, hx⟩ := read_parts small valid mine (Nat.le_of_not_gt long) hx
  obtain ⟨parts', bytes', hy⟩ := read_parts small valid theirs (Nat.le_of_not_gt long) hy
  cases (List.map_inj_right (fun _ _ => NameParse.str_ext)).mp (bytes'.trans bytes.symm)
  rcases hx with ⟨deep, ex, _⟩ | ⟨few, c, rc, readC, _, routeC⟩ <;> rcases hy with ⟨deep', ey, seen⟩ | ⟨few', r, rr, readS, readV, routeS⟩
  · refine open_ seen ?_
    rw [ex] at tv; rw [ey] at tw
    cases tv.unique tw
    refine ⟨Direct.covers (targeted_direct (a := .Unbound) trivial tv), fun rs e => ?_⟩
    have := targeted_direct (a := .Unbound) trivial tv
    rw [e] at this; exact this.elim
  · omega
  · omega
  have textC := readC.text
  have routeC : Routed b (.Advisory hints) c x.address := by
    rcases routeC.leads with route | ⟨shut, _⟩
    · rwa [Serves.shown (advisory_shown rc)] at route
    · exact (shut (advisory_shown rc)).elim
  have readS := readS.serves readV
  have served : (Serves r).unknown = false := (Serves.unknown r).trans (verified_known rr)
  have veiled : (Veils r).unknown = false := (show r.unknown = false from verified_known rr)
  -- A name that is hidden from the caller still led to a place, and the client's address covers what is left without it.
  have both (o : Over s v w) (rest : ∀ a t, r.open.val ≠ [] → Routed b (.Verified aliases) (Veils r) a → Targeted b a t → Over s v t) : Near s v w h := by
    refine ⟨o, fun t e => ?_⟩
    unfold AbsentTarget at th
    split at th <;> rename_i seen
    · rw [th] at e; cases e
    · obtain ⟨_, ta, same⟩ := th
      obtain rfl := RequestAddress.Differing.only (same.symm.trans e)
      obtain ⟨shut, loc, route⟩ := routeS.veiled _ seen
      refine ⟨fun qs e => ?_, rest _ _ shut route ta⟩
      have := targeted_direct (located_direct small loc) tw
      rw [e] at this; exact this
  unfold Routed at routeC
  split at routeC <;> rename_i known
  · have blind {y' w'} (tw : Targeted b y' w') : Over s v w' := by
      rw [routeC] at tv
      unfold Targeted at tv tw
      cases target : b.target <;> rw [target] at tv tw <;> dsimp only at tv tw
      · subst tv; subst tw; exact ⟨rfl, nofun⟩
      · subst tv; exact ⟨trivial, nofun⟩
      · subst tv; exact ⟨trivial, nofun⟩
      · obtain ⟨_, _, proj⟩ := tv
        cases (proj : v = .Unknown); exact ⟨trivial, nofun⟩
    exact both (blind tw) fun _ _ _ _ ta => blind ta
  obtain ⟨keep, keepV⟩ := agree parts bytes few c r rc rr (by simpa using known)
  have near {w'} (h : Shows c.segments.val v w') : Over s v w' :=
    ⟨h.1, fun rs e q e' => bytes ▸ List.mem_map.mpr ⟨Dash, resolved_dash mine rc (h.2 rs e q e'), rfl⟩⟩
  split at routeC <;> rename_i gaps
  · refine both ?_ fun _ _ shut _ _ => (shut (List.eq_nil_iff_forall_not_mem.mpr fun i m => ((keepV shut).same i.val (by rw [gaps]; simp)).1 (mem_gap.mpr m))).elim
    have none_ : (Serves r).missing.val = [] := List.eq_nil_iff_forall_not_mem.mpr fun i m => (keep.same i.val (by rw [gaps]; simp)).1 (mem_gap.mpr m)
    have segs : c.segments.val = (Serves r).segments.val := List.ext_getElem? fun i => (keep.same i (by rw [gaps]; simp)).2
    rcases routeS.leads with routeS | ⟨_, miss, lost⟩
    · unfold Routed at routeS
      rw [ite_eq_right (by rw [served]; exact Bool.noConfusion), ite_eq_left none_, ← segs] at routeS
      exact exact_ routeC routeS
    · rw [Serves.found miss] at segs
      rw [show x.address = .Unbound from (segs ▸ routeC).unique lost] at tv routeC
      exact near (.lost (fun w' t => ⟨covers_exact small (segs ▸ routeC) tv t, fun rs e => by
        have := targeted_direct (located_direct small (segs ▸ routeC)) tv
        rw [e] at this; exact this.elim⟩) tv tw)
  · have tracks {q : alias.Resolution} (k : Keeps c q) (d : Readable q) : Tracks c.segments.val q.segments.val c.missing.val q.missing.val :=
      ⟨k.len, k.same, k.mine, k.theirs, d.text, k.size gaps⟩
    refine both ?_ fun a t shut route ta => ?_
    · have t := tracks keep readS
      rcases routeS.leads with routeS | ⟨_, miss, lost⟩
      · unfold Routed at routeS
        rw [ite_eq_right (by rw [served]; exact Bool.noConfusion)] at routeS
        exact near (covers small t gaps readS.sorted textC routeC routeS tv tw)
      · have sorted := readS.sorted
        rw [Serves.found miss] at t sorted
        exact near (.lost (fun w' tw' => covers small t gaps sorted textC routeC (by rw [ite_eq_left miss]; exact lost) tv tw') tv tw)
    · unfold Routed at route
      rw [ite_eq_right (by rw [veiled]; exact Bool.noConfusion)] at route
      exact near (covers small (tracks (keepV shut) readV) gaps readV.sorted textC routeC route tv ta)

#print axioms views
end AuthzProof.AliasViews
