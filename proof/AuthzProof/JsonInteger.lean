module
public import AuthzProof.JsonDigits

/-! Reading a JSON number as an integer of any width returns on every input. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do

set_option linter.deprecated.syntax false

namespace AuthzProof.JsonInteger
open Triple JsonText JsonDigits

set_option maxHeartbeats 4000000 in
@[spec] theorem parse_integer_spec (raw : Slice Std.U8) (width unsigned) :
    ⦃⌜raw.val.length < 2 ^ 40⌝⦄ request.json.parse_integer raw width unsigned ⦃⇓ _ => ⌜True⌝⦄ := by
  refine total_iff.mpr fun short => total (P := True) ?_ trivial
  have none : Digits [] := by simp [Digits]
  have len : raw.len.val = raw.val.length := by simp
  have nonzero : ∀ (a : Std.U64) h, ¬a = ⟨0, h⟩ → 1 ≤ a.val := fun a h ne =>
    Nat.pos_of_ne_zero fun e => ne (UScalar.val_inj e)
  unfold request.json.parse_integer
  refine cut (fun r : core.result.Result Std.Usize json.Error => ∀ p, r = .Ok p → 0 < p.val) (by steps) fun r h => ?_
  rcases r with stop | _
  case Err => mvcgen
  have first := h stop rfl
  tidy
  extract_lets -underBinder +onlyGivenNames i
  refine arms (fun _ => by mvcgen) fun same => ?_
  have full : 0 < raw.val.length := by grind
  refine cut (fun _ => True) (by steps) fun head _ => ?_
  join signed every : fun p : Std.Usize × Bool => p.1.val ≤ raw.val.length
  · mvcgen -trivial [every]; all_goals grind
  rintro ⟨i, negative⟩ hi
  tidy
  refine cut (fun r : Std.Usize × alloc.vec.Vec Std.U8 => r.1.val ≤ raw.val.length ∧ Digits r.2.val ∧
      r.2.val.length ≤ r.1.val) (by steps) fun ⟨i, digits⟩ ⟨hi, hd, few⟩ => ?_
  tidy
  join fraction every : fun r : Std.Usize × alloc.vec.Vec Std.U8 × Std.I64 =>
    r.1.val ≤ raw.val.length ∧ Digits r.2.1.val ∧ r.2.1.val.length ≤ r.1.val ∧
      0 ≤ r.2.2.val ∧ r.2.2.val < 2 ^ 41
  · mvcgen -trivial [every]; all_goals first | grind [signed_val, - UScalar.val_inj] | grind [signed_val]
  rintro ⟨i, digits, frac⟩ ⟨hi, hd, few, lo, hi'⟩
  tidy
  join exponent every : fun e : Std.I64 => -100000000 < e.val ∧ e.val < 100000000
  · mvcgen -trivial [every]; all_goals first | grind [signed_val, - UScalar.val_inj] | grind [signed_val]
  rintro exp ⟨elo, ehi⟩
  tidy
  mvcgen -trivial; all_goals first | grind [signed_val, - UScalar.val_inj] | grind [signed_val]

end AuthzProof.JsonInteger
