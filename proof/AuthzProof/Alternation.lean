module
public import AuthzProof.Pattern
public import AuthzProof.Prefix

/-! Collection literals and IDs alternate in every declared pattern (§4.2). -/

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.Alternation
open Hierarchy

/-- A literal stands at every even depth and an ID at every odd one. -/
def Alternates (xs : List domain.Atom) : Prop :=
  ∀ i (h : i < xs.length), (∃ v, xs[i] = .Literal v) ↔ i % 2 = 0

theorem Alternates.take {xs} (h : Alternates xs) (n) : Alternates (xs.take n) := fun i hi => by
  rw [List.getElem_take]; exact h i (by rw [List.length_take] at hi; omega)

theorem Alternates.snoc {xs a} (h : Alternates xs) (ha : (∃ v, a = .Literal v) ↔ xs.length % 2 = 0) :
    Alternates (xs ++ [a]) := fun i hi => by
  by_cases e : i < xs.length
  · rw [List.getElem_append_left e]; exact h i e
  · obtain rfl : i = xs.length := by simp at hi; omega
    simpa using ha

def Regular (ps : List domain.Pattern) : Prop := ∀ p ∈ ps, Alternates p.atoms.val

theorem Alternates.nil : Alternates [] := fun _ h => absurd h (Nat.not_lt_zero _)

theorem atom_same (a : domain.Atom) : domain.Atom.Insts.CoreCloneClone.clone a = .ok a := by
  cases a <;> simp [domain.Atom.Insts.CoreCloneClone.clone, textClone]

theorem pattern_same (a : domain.Pattern) : domain.Pattern.Insts.CoreCloneClone.clone a = .ok a := by
  unfold domain.Pattern.Insts.CoreCloneClone.clone
  rw [alloc.vec.CloneVec.clone_eq_self_iff.mpr fun x _ => atom_same x]; rfl

theorem patterns_same (v : alloc.vec.Vec domain.Pattern) :
    alloc.vec.CloneVec.clone domain.Pattern.Insts.CoreCloneClone v = .ok v :=
  alloc.vec.CloneVec.clone_eq_self_iff.mpr fun x _ => pattern_same x

/-- Between alternating patterns, overlapping is agreeing on every literal, so it is transitive. -/
theorem overlaps_congr {p q r : domain.Pattern} (hp : Alternates p.atoms.val) (hq : Alternates q.atoms.val)
    (h : Overlaps p q) : Overlaps p r ↔ Overlaps q r := by
  obtain ⟨len, lit⟩ := h
  have same : ∀ i (hi : i < p.atoms.val.length) (hj : i < q.atoms.val.length) v,
      p.atoms.val[i] = .Literal v ↔ q.atoms.val[i] = .Literal v := fun i hi hj v => by
    constructor
    · intro e
      obtain ⟨w, e'⟩ := (hq i hj).mpr ((hp i hi).mp ⟨v, e⟩)
      rw [e', lit i hi hj v w e e']
    · intro e
      obtain ⟨w, e'⟩ := (hp i hi).mpr ((hq i hj).mp ⟨v, e⟩)
      rw [e', lit i hi hj w v e' e]
  constructor
  · rintro ⟨l, f⟩
    exact ⟨len ▸ l, fun i hi hr u v a b => f i (by omega) hr u v ((same i (by omega) hi u).mpr a) b⟩
  · rintro ⟨l, f⟩
    exact ⟨len.trans l, fun i hi hr u v a b => f i (by omega) hr u v ((same i hi (by omega) u).mp a) b⟩

end AuthzProof.Alternation
