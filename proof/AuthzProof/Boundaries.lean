module
public import AuthzProof.BoundaryPattern

/-! §3.6. A boundary must intersect its key's domain at or above
    a possible target. For a range, withholding depends on the
    declared boundary and fixed prefix, never on the rules below it. -/
@[expose] public section
open Aeneas.Bounded authz policy.document
namespace AuthzProof.Grants
open Gives

def Compatible (p q : domain.Pattern) :=
  ∀ k < min p.atoms.val.length q.atoms.val.length,
    ∀ a b, p.atoms.val[k]? = some (.Literal a) → q.atoms.val[k]? = some (.Literal b) → a = b

theorem compatible (p q : domain.Pattern) :
    Tests (policy.expand.patterns_overlap p q) (Compatible p q) := by
  refine indexed_all (policy.expand.patterns_overlap_loop.body p q) _
    (min p.atoms.val.length q.atoms.val.length) (Nat.lt_of_le_of_lt (Nat.min_le_left ..) p.atoms.bound) ?_ ?_
  · intro i endAt
    by_cases left : i < alloc.vec.Vec.len p.atoms
    · have := ShapeBound.below.mp left
      have stop : ¬ i < alloc.vec.Vec.len q.atoms := mt ShapeBound.below.mp (by omega)
      simp [policy.expand.patterns_overlap_loop.body,left,stop]
    simp [policy.expand.patterns_overlap_loop.body,left]
  intro i j lt next
  have l : i.val < p.atoms.val.length := by omega
  have r : i.val < q.atoms.val.length := by omega
  have left : i < alloc.vec.Vec.len p.atoms := ShapeBound.below.mpr l
  have right : i < alloc.vec.Vec.len q.atoms := ShapeBound.below.mpr r
  simp only [policy.expand.patterns_overlap_loop.body,left,right,ite_true,alloc.vec.Vec.index_usize_eq,
    alloc.vec.Vec.deref_eq,Slice.index_usize_of_lt p.atoms i l,Slice.index_usize_of_lt q.atoms i r,
    bind_ok,List.getElem?_eq_getElem l,List.getElem?_eq_getElem r,SchemaRules.advance_known i j next]
  cases p.atoms.val[i.val] <;> cases q.atoms.val[i.val] <;>
    simp [policy.expand.atom_overlaps,Lookup.equal] <;> grind

def ReachedLevel (ps : Slice domain.Pattern) (level : domain.Pattern) :=
  ∃ p ∈ ps.val, level.atoms.val.length ≤ p.atoms.val.length ∧ Compatible level p

theorem reached_level (ps : Slice domain.Pattern) (level : domain.Pattern) :
    Tests (policy.expand.key_patterns_overlap_level ps level) (ReachedLevel ps level) := by
  refine Scan.any (policy.expand.key_patterns_overlap_level_loop.body level) _ rfl ?_ ps.val
  intro p xs
  obtain ⟨b,run,law⟩ := compatible level p
  have check : alloc.vec.Vec.len level.atoms ≤ alloc.vec.Vec.len p.atoms ↔
      level.atoms.val.length ≤ p.atoms.val.length := by
    change (Slice.len level.atoms).val ≤ (Slice.len p.atoms).val ↔ _;simp
  by_cases lt : alloc.vec.Vec.len level.atoms ≤ alloc.vec.Vec.len p.atoms <;> cases b <;>
    simp [policy.expand.key_patterns_overlap_level_loop.body,← check,lt,run,← law]

def BoundaryValid (c : descriptor.Catalog) (b : Boundary) :=
  ∃ k, Scan.First (fun k => k.permission.key = b.key) c.keys.val k ∧
    Level b.level ∧ ReachedLevel k.patterns b.level

theorem boundary_valid (c : descriptor.Catalog) (b : Boundary) (live : LiteralStorage b.level) :
    Tests (policy.expand.boundary_level_ok c b) (BoundaryValid c b) := by
  obtain ⟨k,run,look⟩ := Lookup.key c b.key
  have exactKey (key) : Scan.First (fun x => x.permission.key = b.key) c.keys.val key ↔ some key = k :=
    ⟨fun h => (look.unique (y := some key) h).symm,fun e => by rw [← e] at look;exact look⟩
  simp only [Tests,policy.expand.boundary_level_ok,alloc.string.String.deref,alloc.string.String.as_str,
    bind_ok,run,BoundaryValid,exactKey]
  cases k with
  | none => simp
  | some k =>
    obtain ⟨a,check,valid⟩ := level_valid b.level live
    obtain ⟨d,test,inside⟩ := reached_level k.patterns b.level
    cases a <;> cases d <;> simp [check,test,← valid,← inside]

theorem boundaries (c : descriptor.Catalog) (p : Policy)
    (live : ∀ b ∈ p.boundaries.val, LiteralStorage b.level) :
    Gives Eq (policy.expand.Policy.validate_boundaries p c)
      (Check (∀ b ∈ p.boundaries.val, BoundaryValid c b) .InvalidPrivacy) := by
  refine all_checked (policy.expand.Policy.validate_boundaries_loop.body c)
    (BoundaryValid c) _ p.boundaries.val rfl ?_
  intro b mem xs
  obtain ⟨ok,run,spec⟩ := boundary_valid c b (live b mem)
  cases ok <;> simp [policy.expand.Policy.validate_boundaries_loop.body,run,← spec]

def LiteralAtom : domain.Atom → Bool
  | .Literal _ => true
  | .Id _ => false

def FixedLength (p : domain.Pattern) := (p.atoms.val.takeWhile LiteralAtom).length

theorem fixed (p : domain.Pattern) :
    ∃ k, domain.Pattern.fixed p = .ok k ∧ k.val = FixedLength p := by
  let body := domain.Pattern.fixed_loop.body p
  suffices aux : ∀ (xs : List domain.Atom) (i : Std.Usize) (fuel : Nat),
      i.val + xs.length = p.atoms.val.length → p.atoms.val.drop i.val = xs → xs.length < fuel →
      ∃ k, iterate body fuel i = .ok k ∧ k.val = i.val + (xs.takeWhile LiteralAtom).length by
    obtain ⟨k,run,eq⟩ := aux _ ⟨0,by decide⟩ _ (Nat.zero_add _) rfl p.atoms.bound
    exact ⟨k,run,by simpa [FixedLength] using eq⟩
  intro xs
  induction xs with
  | nil =>
    intro i fuel len _ budget
    have stop : ¬ i < alloc.vec.Vec.len p.atoms := mt ShapeBound.below.mp (by simp at len;omega)
    cases fuel with
    | zero => omega
    | succ n => exact ⟨i,SchemaRules.iterate_done (by simp [body,domain.Pattern.fixed_loop.body,stop]),rfl⟩
  | cons x xs ih =>
    intro i fuel len drop budget
    rw [List.length_cons] at len budget
    have lt : i.val < p.atoms.val.length := by omega
    have more : i < alloc.vec.Vec.len p.atoms := ShapeBound.below.mpr lt
    rw [List.drop_eq_getElem_cons lt,List.cons.injEq] at drop
    have here : p.atoms.val[i.val]? = some x := by rw [List.getElem?_eq_getElem lt,drop.1]
    cases fuel with
    | zero => omega
    | succ n =>
      cases x with
      | Id _ =>
        exact ⟨i,SchemaRules.iterate_done (by
          simp [body,domain.Pattern.fixed_loop.body,more,SchemaRules.index_known here]),rfl⟩
      | Literal _ =>
        let j : Std.Usize := ⟨i.val+1,Nat.lt_of_le_of_lt lt p.atoms.bound⟩
        have go : body i = .ok (.cont j) := by
          simp [body,domain.Pattern.fixed_loop.body,more,SchemaRules.index_known here,SchemaRules.advance_known i j rfl]
        obtain ⟨k,run,eq⟩ := ih j n (by dsimp [j];omega) drop.2 (by omega)
        exact ⟨k,(SchemaRules.iterate_step go).trans run,by
          rw [eq,List.takeWhile];simp [LiteralAtom,j];omega⟩

def PrivateBelow (bs : Slice Boundary) (key : Str) (region : domain.Pattern) :=
  ∃ b ∈ bs.val, b.key = key ∧ b.level.atoms.val.length > FixedLength region ∧ Compatible b.level region

theorem private_below (bs : Slice Boundary) (key : Str) (region : domain.Pattern) :
    Tests (policy.expand.private_below bs key region) (PrivateBelow bs key region) := by
  obtain ⟨k,run,len⟩ := fixed region
  refine Scan.any (policy.expand.private_below_loop.body key region) _ rfl ?_ bs.val
  intro b xs
  obtain ⟨x,test,law⟩ := compatible b.level region
  have gt : alloc.vec.Vec.len b.level.atoms > k ↔ b.level.atoms.val.length > FixedLength region :=
    ShapeBound.below.trans (by rw [len])
  by_cases eq : b.key = key <;> by_cases deeper : alloc.vec.Vec.len b.level.atoms > k <;> cases x <;>
    simp [policy.expand.private_below_loop.body,Lookup.equal,eq,run,← gt,deeper,test,← law]

#print axioms boundaries
#print axioms private_below
end AuthzProof.Grants
