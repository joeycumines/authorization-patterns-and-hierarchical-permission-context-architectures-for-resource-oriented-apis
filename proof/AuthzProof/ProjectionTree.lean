module
public import AuthzProof.NameOrder

/-! §3.6. The cells of one key under an anchor form a tree under strict
    containment. A boundary stays a hole only where the verdict changes, and
    a hole-free claim joins its children only if nothing below it differs. Both
    results are stated on containment alone. -/

@[expose] public section
namespace AuthzProof.ProjectionTree

/-- `A r d`: cell `r` strictly contains cell `d`. Cells are numbered in name order, so a cell comes
    after every cell containing it, and cell 0 is the anchor. -/
structure Forest (n : Nat) (A : Nat → Nat → Prop) : Prop where
  lt : ∀ {r d}, A r d → r < d ∧ d < n
  trans : ∀ {a b c}, A a b → A b c → A a c
  linear : ∀ {a b c}, A a c → A b c → a = b ∨ A a b ∨ A b a
  root : ∀ {d}, 0 < d → d < n → A 0 d

/-- The nearest cell strictly containing `d`. -/
def Parent (A : Nat → Nat → Prop) (q d : Nat) : Prop := A q d ∧ ∀ r, A r d → r = q ∨ A r q

variable {n : Nat} {A : Nat → Nat → Prop} {κ : Type} {K : Nat → κ}

theorem Forest.unique (f : Forest n A) {q r d} (h : Parent A q d) (g : Parent A r d) : q = r := by
  rcases h.2 r g.1 with e | up
  · exact e.symm
  rcases g.2 q h.1 with e | down
  · exact e
  · have := f.lt up; have := f.lt down; omega

theorem Forest.nearest (f : Forest n A) {q d} (h : A q d) : ∃ r, Parent A r d ∧ (r = q ∨ A q r) := by
  classical
  by_cases last : ∀ r, A r d → r = q ∨ A r q
  · exact ⟨q, ⟨h, last⟩, .inl rfl⟩
  · obtain ⟨r, up, ne, no⟩ : ∃ r, A r d ∧ r ≠ q ∧ ¬ A r q := by
      apply Classical.byContradiction; intro none
      exact last fun r up => Classical.byContradiction fun no => none ⟨r, up, fun e => no (.inl e), fun e => no (.inr e)⟩
    have deeper : A q r := by
      rcases f.linear h up with e | e | e
      · exact absurd e.symm ne
      · exact e
      · exact absurd e no
    have := f.lt deeper; have := f.lt up
    obtain ⟨p, par, at_⟩ := f.nearest up
    exact ⟨p, par, .inr (at_.elim (· ▸ deeper) (f.trans deeper))⟩
termination_by d - q

theorem Forest.parent (f : Forest n A) {d} (pos : 0 < d) (lt : d < n) : ∃ q, Parent A q d :=
  let ⟨r, h, _⟩ := f.nearest (f.root pos lt); ⟨r, h⟩

/-- The child of `q` on the way to `d`. -/
theorem Forest.toward (f : Forest n A) {q d} (h : A q d) : ∃ c, Parent A q c ∧ (c = d ∨ A c d) := by
  obtain ⟨r, par, at_⟩ := f.nearest h
  rcases at_ with rfl | below
  · exact ⟨d, par, .inl rfl⟩
  · have := f.lt par.1
    obtain ⟨c, first, on⟩ := f.toward below
    exact ⟨c, first, .inr (on.elim (· ▸ par.1) (f.trans · par.1))⟩
termination_by d

/-- Something below `q` has a different verdict. -/
def Mixed (A : Nat → Nat → Prop) (K : Nat → κ) (q : Nat) : Prop := ∃ d, A q d ∧ K d ≠ K q

/-- The nearest cells below `q` whose verdict differs. -/
def Turns (A : Nat → Nat → Prop) (K : Nat → κ) (q d : Nat) : Prop :=
  A q d ∧ K d ≠ K q ∧ ∀ r, A q r → A r d → K r = K q

/-- What remains below a cell after merging. A grant-shaped cell joins its children only when all of
    them can go. -/
def Rest (whole : Bool) (A : Nat → Nat → Prop) (K : Nat → κ) (q d : Nat) : Prop :=
  if whole then Mixed A K q ∧ Parent A q d else Turns A K q d

/-- Whether `q` takes in its child `c`. -/
def Joins (whole : Bool) (A : Nat → Nat → Prop) (K : Nat → κ) (q c : Nat) : Prop :=
  if whole then ¬ Mixed A K q else K c = K q

/-- What the merge collects at `p`: children that differ, and what remains below children that agree. -/
def Collected (whole : Bool) (A : Nat → Nat → Prop) (K : Nat → κ) (p d : Nat) : Prop :=
  (Parent A p d ∧ K d ≠ K p) ∨ ∃ c, Parent A p c ∧ K c = K p ∧ Rest whole A K c d

theorem Rest.below {whole q d} (h : Rest whole A K q d) : A q d := by
  cases whole
  · exact h.1
  · exact h.2.1

theorem Collected.below (f : Forest n A) {whole p d} (h : Collected whole A K p d) : A p d := by
  rcases h with h | ⟨c, par, _, rest⟩
  · exact h.1.1
  · exact f.trans par.1 rest.below

theorem turns_iff (f : Forest n A) {p d} : Turns A K p d ↔ Collected false A K p d := by
  constructor
  · rintro ⟨below, ne, same⟩
    obtain ⟨c, par, rfl | on⟩ := f.toward below
    · exact .inl ⟨par, ne⟩
    · have agree := same c par.1 on
      exact .inr ⟨c, par, agree, on, agree ▸ ne, fun r h g => agree ▸ same r (f.trans par.1 h) g⟩
  · rintro (⟨par, ne⟩ | ⟨c, par, agree, on, ne, same⟩)
    · refine ⟨par.1, ne, fun r h g => ?_⟩
      rcases par.2 r g with rfl | up
      · rfl
      · have := f.lt h; have := f.lt up; omega
    · refine ⟨f.trans par.1 on, agree ▸ ne, fun r h g => ?_⟩
      rcases f.linear g on with rfl | up | down
      · exact agree
      · rcases par.2 r up with rfl | up
        · rfl
        · have := f.lt h; have := f.lt up; omega
      · exact (same r down g).trans agree

/-- Everything below agrees exactly when the merge has nothing left. -/
theorem mixed_iff (f : Forest n A) {p} : Mixed A K p ↔ ∃ d, Collected true A K p d := by
  constructor
  · rintro ⟨d, below, ne⟩
    obtain ⟨c, par, rfl | on⟩ := f.toward below
    · exact ⟨_, .inl ⟨par, ne⟩⟩
    · by_cases agree : K c = K p
      · obtain ⟨e, first, _⟩ := f.toward on
        exact ⟨e, .inr ⟨c, par, agree, ⟨d, on, agree ▸ ne⟩, first⟩⟩
      · exact ⟨c, .inl ⟨par, agree⟩⟩
  · rintro ⟨d, ⟨par, ne⟩ | ⟨c, par, agree, ⟨e, on, ne⟩, _⟩⟩
    · exact ⟨d, par.1, ne⟩
    · exact ⟨e, f.trans par.1 on, agree ▸ ne⟩

/-- Nothing collected at `p` was taken in by its own parent, unless that is `p` itself. -/
theorem Rest.stands (f : Forest n A) {whole c d q} (h : Rest whole A K c d) (par : Parent A q d) :
    ¬ Joins whole A K q d := by
  cases whole
  · obtain ⟨below, ne, same⟩ := h
    intro (joined : K d = K q)
    rcases par.2 c below with rfl | up
    · exact ne joined
    · exact ne (joined.trans (same q up par.1))
  · obtain ⟨mixed, below⟩ := h
    intro (joined : ¬ Mixed A K q)
    exact joined (f.unique below par ▸ mixed)

/-- Two different children of a cell have nothing below them in common. -/
theorem Forest.apart (f : Forest n A) {p a b d} (ha : Parent A p a) (hb : Parent A p b)
    (da : a = d ∨ A a d) (db : b = d ∨ A b d) : a = b := by
  have no {a b} (ha : Parent A p a) (hb : Parent A p b) (h : A a b) : False := by
    rcases hb.2 a h with rfl | up
    · have := f.lt ha.1; omega
    · have := f.lt ha.1; have := f.lt up; omega
  rcases da with rfl | da <;> rcases db with rfl | db
  · rfl
  · exact (no hb ha db).elim
  · exact (no ha hb da).elim
  · rcases f.linear da db with e | e | e
    · exact e
    · exact (no ha hb e).elim
    · exact (no hb ha e).elim

end AuthzProof.ProjectionTree
