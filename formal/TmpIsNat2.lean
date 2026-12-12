import Authz

namespace Authz

def isNatShape (cs : List Char) : Bool :=
  !cs.isEmpty && cs.all (fun c => c.isDigit || c = '_') && !(['_', '_'] <:+: cs) &&
    cs.head? != some '_' && cs.getLast? != some '_'

theorem String.isNat_eq_shape (s : String) : String.isNat s = isNatShape s.toList := by
  apply Bool.eq_iff_iff.mpr
  rw [String.isNat_iff]
  simp [isNatShape, String.toList_eq_nil_iff, List.isEmpty_iff, and_assoc]

end Authz
