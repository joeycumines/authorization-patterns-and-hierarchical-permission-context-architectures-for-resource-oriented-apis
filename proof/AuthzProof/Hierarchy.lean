module
public import AuthzProof.NameParse

/-!
§1.4 uses an open domain of possible names, not just the rows present
today. In particular, part 2 explicitly quantifies over unbounded IDs.
Represent those segments by arbitrary UTF-8 byte lists. A successful
concrete parse has additional transport bounds; we never invoke a theorem
about infinite choice to manufacture a bounded request.
-/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.Hierarchy

abbrev Path := List (List Std.U8)

/-- The path above a resource: a collection and its ID shorter, or only a singleton's literal (§4.2). -/
def above (xs : List α) : List α := xs.take (xs.length - if xs.length % 2 = 0 then 2 else 1)

def Denotes (n : name.Name) (p : Path) : Prop :=
  p = n.segments.val.map NameFields.octets

theorem prefix_iff {left right : name.Name} {s t : Path}
    (hs : Denotes left s) (ht : Denotes right t) : Covers left right ↔ s <+: t := by
  unfold Denotes at hs ht
  subst s t
  rw [Covers, List.prefix_iff_eq_take, List.prefix_iff_eq_take, List.length_map,
    ← List.map_take]
  exact (List.map_inj_right (f := NameFields.octets) (fun _ _ => NameParse.str_ext)).symm

def Universal (domain allow : Path → Prop) (s : Path) : Prop :=
  ∀ x, domain x → s <+: x → allow x

def Downward (domain allow : Path → Prop) : Prop :=
  ∀ s x, domain s → domain x → s <+: x → allow s → allow x

theorem monotone_iff (domain allow : Path → Prop) :
    Downward domain allow ↔ ∀ s, domain s → (allow s ↔ Universal domain allow s) := by
  constructor
  · intro down s hs
    exact ⟨fun h x hx below => down s x hs hx below h,
      fun all => all s hs ⟨[], by simp⟩⟩
  · intro h s x hs hx below allowed
    exact (h s hs).mp allowed x hx below

def Permitted (grants : List Path) (x : Path) : Prop :=
  ∃ g ∈ grants, g <+: x

theorem additive_downward (domain : Path → Prop) (grants : List Path) :
    Downward domain (Permitted grants) := by
  rintro _ _ _ _ below ⟨g, member, above⟩
  exact ⟨g, member, above.trans below⟩

theorem ancestor_suffices {domain : Path → Prop} {grants : List Path} {s : Path}
    (h : Permitted grants s) : Universal domain (Permitted grants) s := by
  obtain ⟨g, member, above⟩ := h
  exact fun _ _ below => ⟨g, member, above.trans below⟩

def OpenID (bs : List Std.U8) : Prop := Segment bs ∧ Utf8Valid bs

def Describes (a : domain.Atom) (bs : List Std.U8) : Prop :=
  match a with
  | .Literal text => text.bytes.val = bs
  | .Id _ => OpenID bs

def Realizes (p : domain.Pattern) (x : Path) : Prop :=
  p.atoms.val.length = x.length ∧
    ∀ (i : Nat) (hi : i < p.atoms.val.length) (hj : i < x.length),
      Describes (p.atoms.val[i]'hi) (x[i]'hj)

def Domain (patterns : List domain.Pattern) (x : Path) : Prop :=
  ∃ p ∈ patterns, Realizes p x

/-- Total spelling bytes of a path: segment bytes plus one slash between segments. -/
def PathBytes (x : Path) : Nat :=
  (x.map List.length).sum + if x.isEmpty then 0 else x.length - 1

def BoundedPath (x : Path) : Prop :=
  x.length ≤ 256 ∧ PathBytes x ≤ 65536

theorem PathBytes_nil : PathBytes [] = 0 := rfl

theorem PathBytes_singleton (x : List Std.U8) : PathBytes [x] = x.length := by
  simp [PathBytes]

theorem PathBytes_append (xs ys : Path) :
    PathBytes (xs ++ ys) = PathBytes xs + PathBytes ys +
      (if xs.isEmpty ∨ ys.isEmpty then 0 else 1) := by
  rcases xs with _ | ⟨x, xs⟩ <;> rcases ys with _ | ⟨y, ys⟩ <;>
    simp [PathBytes] <;> omega

theorem PathBytes_append_singleton (xs : Path) (x : List Std.U8) :
    PathBytes (xs ++ [x]) = PathBytes xs + (if xs.isEmpty then 0 else 1) + x.length := by
  rw [PathBytes_append]
  simp only [PathBytes_singleton]
  by_cases h : xs.isEmpty <;> simp [h] <;> omega

theorem PathBytes_prefix {xs ys : Path} (h : xs <+: ys) : PathBytes xs ≤ PathBytes ys := by
  obtain ⟨tail, rfl⟩ := h
  rw [PathBytes_append]
  omega

/-- The shortest spelling of one atom: a literal's bytes or one byte for an ID. -/
def AtomWidth : domain.Atom → Nat
  | .Literal text => text.bytes.val.length
  | .Id _ => 1

/-- Bytes still needed after `start` fixed segments of a pattern: each later
    atom's shortest spelling plus one slash before every atom after the root. -/
def CompletionCost (atoms : List domain.Atom) (start : Nat) : Nat :=
  ((atoms.drop start).map AtomWidth).sum +
    if start = 0 then atoms.length - 1 else atoms.length - start

theorem CompletionCost_step {atoms : List domain.Atom} {i : Nat} (hi : i < atoms.length) :
    CompletionCost atoms i =
      (if i = 0 then 0 else 1) + AtomWidth (atoms[i]'hi) + CompletionCost atoms (i + 1) := by
  unfold CompletionCost
  rw [List.drop_eq_getElem_cons hi]
  simp only [List.map_cons, List.sum_cons]
  by_cases h0 : i = 0
  · subst i
    simp
    omega
  · have h1 : i + 1 ≠ 0 := by omega
    simp [h0]
    omega

theorem CompletionCost_end (atoms : List domain.Atom) :
    CompletionCost atoms atoms.length = 0 := by
  unfold CompletionCost
  simp only [List.drop_length, List.map_nil, List.sum_nil, Nat.zero_add]
  split <;> omega

/-- A segment agrees with an atom at its shortest possible spelling. -/
def AtomFits (a : domain.Atom) (bs : List Std.U8) : Prop :=
  match a with
  | .Literal text => text.bytes.val = bs
  | .Id _ => bs ≠ []

theorem AtomWidth_le_of_fits {a : domain.Atom} {bs : List Std.U8} (h : AtomFits a bs) :
    AtomWidth a ≤ bs.length := by
  cases a with
  | Literal text =>
    simp only [AtomFits, AtomWidth] at h ⊢
    rw [h]
    exact Nat.le_refl _
  | Id _ =>
    simp only [AtomFits, AtomWidth] at h ⊢
    exact Nat.succ_le_of_lt (List.length_pos_iff.mpr h)

/-- `scope` is structurally compatible with the pattern's prefix. -/
def PrefixCompatible (p : domain.Pattern) (scope : name.Name) : Prop :=
  scope.segments.val.length ≤ p.atoms.val.length ∧
    ∀ i (hs : i < scope.segments.val.length) (hp : i < p.atoms.val.length) value,
      p.atoms.val[i]'hp = .Literal value → value = scope.segments.val[i]'hs

/-- A pattern can name at least one legal completion at or below `s` within
    the name byte and segment bounds. Admitting an identifier also needs the
    canonical segment/UTF-8 invariant, stated separately by `ValidPrefixIDs`. -/
def Reaches (p : domain.Pattern) (s : name.Name) : Prop :=
  p.atoms.val.length ≤ 256 ∧ s.segments.val.length ≤ 256 ∧
    PrefixCompatible p s ∧
    PathBytes (s.segments.val.map NameFields.octets) +
      CompletionCost p.atoms.val s.segments.val.length ≤ 65536

/-- All segments of a name are nonempty. Canonical names satisfy this; it is
    the exact additional fact needed to lower-bound a completion by a concrete
    descendant prefix. -/
def NonemptySegments (s : name.Name) : Prop :=
  ∀ seg ∈ s.segments.val, seg.bytes.val ≠ []

def Binds (p : domain.Pattern) (x : name.Name) : Prop :=
  Reaches p x ∧ x.segments.val.length = p.atoms.val.length

def ReachKey (k : descriptor.Key) (scope : name.Name) : Prop :=
  ∃ p ∈ k.patterns.val, Reaches p scope

private theorem append_cost_mono (atoms : List domain.Atom) (pref suf : List Str)
    (bound : pref.length + suf.length ≤ atoms.length)
    (fits : ∀ k (hk : k < suf.length),
      AtomFits (atoms[pref.length + k]'(by omega)) suf[k].bytes.val) :
    PathBytes (pref.map NameFields.octets) + CompletionCost atoms pref.length ≤
      PathBytes ((pref ++ suf).map NameFields.octets) +
        CompletionCost atoms (pref.length + suf.length) := by
  induction suf generalizing pref with
  | nil => simp
  | cons seg rest ih =>
    have room : pref.length < atoms.length := by simp at bound; omega
    have step := CompletionCost_step (atoms := atoms) (i := pref.length) room
    have width := AtomWidth_le_of_fits (a := (atoms[pref.length]'room)) (bs := seg.bytes.val)
      (fits 0 (by simp))
    have single : PathBytes (pref.map NameFields.octets) + CompletionCost atoms pref.length ≤
        PathBytes ((pref ++ [seg]).map NameFields.octets) +
          CompletionCost atoms (pref.length + 1) := by
      rw [List.map_append, List.map_singleton, PathBytes_append_singleton, step]
      simp only [NameFields.octets, List.isEmpty_map]
      by_cases emp : pref.isEmpty
      · have hp : pref = [] := List.isEmpty_iff.mp emp
        subst pref
        simp at width ⊢
        omega
      · have nonzero : pref.length ≠ 0 := by
          simpa [List.isEmpty_iff] using emp
        simp only [emp, nonzero, Bool.false_eq_true, ↓reduceIte]
        omega
    have more := ih (pref ++ [seg]) (by simp at bound ⊢; omega)
      (by
        intro k hk
        have hk' : k + 1 < rest.length + 1 := by simp; omega
        have got := fits (k + 1) (by simp at hk' ⊢; exact hk')
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using got)
    have more' : PathBytes ((pref ++ [seg]).map NameFields.octets) +
          CompletionCost atoms (pref.length + 1) ≤
        PathBytes ((pref ++ seg :: rest).map NameFields.octets) +
          CompletionCost atoms (pref.length + (seg :: rest).length) := by
      have hlist : (pref ++ [seg]) ++ rest = pref ++ (seg :: rest) := by simp
      have hlen : (pref ++ [seg]).length + rest.length =
          pref.length + (seg :: rest).length := by simp; omega
      have hL : (pref ++ [seg]).length = pref.length + 1 := by simp
      rw [hlist, hlen, hL] at more
      exact more
    exact Nat.le_trans single more'

theorem Reaches.above {p : domain.Pattern} {s t : name.Name}
    (h : Reaches p t) (a : Covers s t) (nonempty : NonemptySegments t) : Reaches p s := by
  obtain ⟨hatoms, hsegs, hcompat, hbudget⟩ := h
  unfold Covers at a
  obtain ⟨suf, heq⟩ := a
  have hEq : s.segments.val ++ suf = t.segments.val := heq
  unfold PrefixCompatible at hcompat
  rw [← hEq] at hcompat hsegs hbudget
  simp only [List.length_append] at hcompat hsegs hbudget
  rcases hcompat with ⟨hclen, hclit⟩
  have hlen : s.segments.val.length + suf.length ≤ p.atoms.val.length := by
    simpa using hclen
  have fits : ∀ k (hk : k < suf.length),
      AtomFits (p.atoms.val[s.segments.val.length + k]'(by omega)) suf[k].bytes.val := by
    intro k hk
    have atSegs : s.segments.val.length + k < s.segments.val.length + suf.length := by
      omega
    have atAtoms : s.segments.val.length + k < p.atoms.val.length := by omega
    cases atom : p.atoms.val[s.segments.val.length + k]'atAtoms with
    | Literal value =>
      have eq := hclit (s.segments.val.length + k) atSegs atAtoms value atom
      simp only [AtomFits]
      have valueEq : value = suf[k] := by
        rw [List.getElem_append_right (Nat.le_add_right _ _)] at eq
        simpa using eq
      exact congrArg (fun s => s.bytes.val) valueEq
    | Id _ =>
      simp only [AtomFits]
      have member : suf[k] ∈ s.segments.val ++ suf := List.mem_append_right _ (List.getElem_mem hk)
      exact nonempty suf[k] (hEq ▸ member)
  have mono := append_cost_mono p.atoms.val s.segments.val suf hlen fits
  have compat : PrefixCompatible p s := by
    refine ⟨by omega, ?_⟩
    intro i hi hp value eq
    have hi' : i < s.segments.val.length + suf.length := by omega
    have got := hclit i hi' hp value eq
    rwa [List.getElem_append_left hi] at got
  refine ⟨hatoms, ?_, compat, ?_⟩
  · omega
  · omega

theorem reached_if_applicable {k : descriptor.Key} {s t : name.Name}
    (domain : ∃ p ∈ k.patterns.val, Binds p t) (covers : Covers s t)
    (nonempty : NonemptySegments t) : ReachKey k s := by
  obtain ⟨p, mem, bound⟩ := domain
  exact ⟨p, mem, bound.1.above covers nonempty⟩

/-- Only the ID half of the alternating grammar is needed here. No
    ordinary ID may be forced to one literal spelling. -/
def OpenSlots (p : domain.Pattern) : Prop :=
  ∀ (i : Nat) (hi : i < p.atoms.val.length), i % 2 = 1 →
    ∃ label, (p.atoms.val[i]'hi) = domain.Atom.Id label

private theorem variant {p : domain.Pattern} {x : Path} {bs : List Std.U8}
    (openSlots : OpenSlots p) (realizes : Realizes p x) (fresh : OpenID bs)
    {i : Nat} (odd : i % 2 = 1) : Realizes p (x.set i bs) := by
  refine ⟨by rw [List.length_set, realizes.1], ?_⟩
  intro j hj hx
  by_cases same : i = j
  · subst j
    obtain ⟨label, eq⟩ := openSlots i hj odd
    rw [List.getElem_set_self, eq]
    exact fresh
  · rw [List.getElem_set_ne same]
    exact realizes.2 j hj (by simpa using hx)

private theorem member_bound {xs : Path} {x} (h : x ∈ xs) :
    x.length ≤ (xs.map List.length).sum := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_add_right ..
    · exact Nat.le_trans (ih h) (Nat.le_add_left ..)

-- One more ASCII byte than all the forbidden spellings combined.
theorem fresh_id (excluded : Path) : ∃ bs, OpenID bs ∧ bs ∉ excluded := by
  let size := (excluded.map List.length).sum
  let a : Std.U8 := ⟨97, by decide⟩
  let bs := List.replicate (size + 1) a
  have all (b : Std.U8) (h : b ∈ bs) : b = a := (List.mem_replicate.mp h).2
  refine ⟨bs, ⟨?_, Utf8Valid.of_ascii (fun b h => by rw [all b h]; decide)⟩, ?_⟩
  · unfold Segment
    have ordinary (b : Std.U8) (h : b ∈ bs) : b.val ≠ 37 ∧ b.val ≠ 47 ∧ b.val ≠ 92 := by
      rw [all b h]
      decide
    refine ⟨?_, ?_, ?_, ?_, ordinary⟩ <;> simp [bs, List.replicate_succ, a]
  · intro h
    have impossible := member_bound h
    rw [List.length_replicate] at impossible
    exact Nat.not_succ_le_self _ impossible

private theorem common_ancestor {s t x : Path} (a : s <+: x) (b : t <+: x)
    (le : s.length ≤ t.length) : s <+: t := by
  apply List.prefix_iff_eq_take.mpr
  rw [List.prefix_iff_eq_take.mp b, List.take_take, Nat.min_eq_left le]
  exact List.prefix_iff_eq_take.mp a

/-- Theorem 1.1(2), including the singleton exception. `site` rules out a
    grant attached at a collection: odd-length grant sites must be declared
    singletons. The scope `s` itself need not be a resource or a domain point. -/
theorem singleton_converse (patterns : List domain.Pattern) (grants : List Path)
    (singleton : Path → Prop)
    (shape : ∀ p ∈ patterns, OpenSlots p)
    (site : ∀ g ∈ grants, g.length % 2 = 0 ∨ singleton g)
    (s : Path) (uniform : Universal (Domain patterns) (Permitted grants) s)
    (noAncestor : ¬ Permitted grants s) :
    ∀ x, Domain patterns x → s <+: x →
      ∃ g ∈ grants, s <+: g ∧ s ≠ g ∧ singleton g ∧ g <+: x := by
  rintro x ⟨p, hp, pattern⟩ below
  let i := s.length + 1 - s.length % 2
  have i_odd : i % 2 = 1 := by dsimp [i]; omega
  have depth : s.length ≤ i := by dsimp [i]; omega
  obtain ⟨id, valid, absent⟩ := fresh_id grants.flatten
  have covers : s <+: x.set i id := by
    rw [List.prefix_iff_eq_take, List.take_set_of_le depth]
    exact List.prefix_iff_eq_take.mp below
  obtain ⟨g, member, above⟩ := uniform (x.set i id)
    ⟨p, hp, variant (shape p hp) pattern valid i_odd⟩ covers
  have short : g.length ≤ i := by
    apply Nat.le_of_not_gt
    intro h
    have eq := above.getElem h
    rw [List.getElem_set_self] at eq
    exact absent (List.mem_flatten.mpr ⟨g, member, eq ▸ List.getElem_mem h⟩)
  have gx : g <+: x := by
    rw [List.prefix_iff_eq_take, List.take_set_of_le short] at above
    exact List.prefix_iff_eq_take.mpr above
  have lower : s.length < g.length := by
    apply Nat.lt_of_not_ge
    intro h
    exact noAncestor ⟨g, member, common_ancestor gx below h⟩
  have odd : g.length % 2 = 1 := by dsimp [i] at short; omega
  exact ⟨g, member, common_ancestor below gx (Nat.le_of_lt lower),
    fun eq => Nat.ne_of_lt lower (congrArg List.length eq),
    (site g member).resolve_left (by omega), gx⟩

end AuthzProof.Hierarchy
