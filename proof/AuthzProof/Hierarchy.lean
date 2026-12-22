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

/-- A pattern can name at least one legal completion at or below `s` within
    the name byte and segment bounds. Instantiating a variable with a *legal*
    identifier additionally needs the canonical spelling invariant. -/
def Reaches (p : domain.Pattern) (s : name.Name) : Prop :=
  ∃ x : Path, Realizes p x ∧ s.segments.val.map NameFields.octets <+: x ∧ BoundedPath x

def Binds (p : domain.Pattern) (x : name.Name) : Prop :=
  Reaches p x ∧ x.segments.val.length = p.atoms.val.length

def ReachKey (k : descriptor.Key) (scope : name.Name) : Prop :=
  ∃ p ∈ k.patterns.val, Reaches p scope

theorem Reaches.above {p : domain.Pattern} {s t : name.Name}
    (h : Reaches p t) (a : Covers s t) : Reaches p s := by
  refine ⟨Nat.le_trans a.length_le h.1, ?_⟩
  intro i hi hj v literal
  exact (a.getElem hi).trans (h.2 i _ hj v literal)

theorem reached_if_applicable {k : descriptor.Key} {s t : name.Name}
    (domain : ∃ p ∈ k.patterns.val, Binds p t) (covers : Covers s t) : ReachKey k s := by
  obtain ⟨p, mem, bound⟩ := domain
  exact ⟨p, mem, bound.1.above covers⟩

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
