module
public import AuthzProof.JsonDigits

/-! Exact range and value of the decimal scaling used by integer fields. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do

set_option linter.deprecated.syntax false

namespace AuthzProof.ProtoJson
open Triple JsonDigits

inductive NaturalWord (n : Nat) : core.result.Result Std.U64 wire.DecodeError → Prop
  | fits {word : Std.U64} (value : word.val = n) : NaturalWord n (.Ok word)
  | overflow (outside : UScalarTy.U64.size ≤ n) : NaturalWord n (.Err .Malformed)

theorem NaturalWord.unique {n a b} (h : NaturalWord n a) (h' : NaturalWord n b) : a = b := by
  cases h with
  | @fits w value =>
    cases h' with
    | fits value' => exact congrArg core.result.Result.Ok (UScalar.val_inj (value.trans value'.symm))
    | overflow outside =>
      exact (Nat.not_lt_of_ge outside (value ▸ w.bound)).elim
  | overflow outside =>
    cases h' with
    | @fits w value => exact (Nat.not_lt_of_ge outside (value ▸ w.bound)).elim
    | overflow _ => rfl

private theorem remaining_power {pos stop : Nat} (step : pos < stop) :
    10 ^ (stop - pos) = 10 * 10 ^ (stop - (pos + 1)) := by
  have succ : stop - pos = stop - (pos + 1) + 1 := by omega
  rw [succ, Nat.pow_succ, Nat.mul_comm]

private theorem scaled_end {m i cap n : Nat} (stop : cap ≤ i)
    (meaning : m * 10 ^ (cap - i) = n) : m = n := by
  simpa [Nat.sub_eq_zero_of_le stop] using meaning

private theorem scaled_step {m i cap n : Nat} (step : i < cap)
    (meaning : m * 10 ^ (cap - i) = n) :
    (m * 10) * 10 ^ (cap - (i + 1)) = n := by
  simpa only [remaining_power step, Nat.mul_assoc] using meaning

private theorem scaled_overflow {m i cap n : Nat} (step : i < cap)
    (meaning : m * 10 ^ (cap - i) = n) (outside : UScalarTy.U64.size ≤ m * 10) :
    UScalarTy.U64.size ≤ n := by
  have stepValue := scaled_step step meaning
  have positive : 1 ≤ 10 ^ (cap - (i + 1)) := Nat.pow_pos (by decide)
  have le : m * 10 ≤ (m * 10) * 10 ^ (cap - (i + 1)) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (m * 10) positive
  exact Nat.le_trans outside (stepValue ▸ le)

theorem scale_magnitude_spec (mag : Std.U64) (scale : Std.Usize) :
    ⦃⌜True⌝⦄ json.scalar.scale_magnitude mag scale
    ⦃⇓ r => ⌜NaturalWord (mag.val * 10 ^ scale.val) r⌝⦄ := by
  let expected := mag.val * 10 ^ scale.val
  have cap := scale.bound
  change ⦃⌜True⌝⦄ json.scalar.scale_magnitude mag scale ⦃⇓ r => ⌜NaturalWord expected r⌝⦄
  unfold json.scalar.scale_magnitude json.scalar.scale_magnitude_loop
  refine loop_total (body := fun (state : Std.U64 × Std.Usize) =>
      json.scalar.scale_magnitude_loop.body scale state.1 state.2)
    (fun state => state.2.val ≤ scale.val ∧ state.1.val * 10 ^ (scale.val - state.2.val) = expected)
    (fun state => scale.val - state.2.val) (NaturalWord expected) ?_ _
    ⟨Nat.zero_le _, by simp [expected]⟩ ?_
  · rintro ⟨m, i⟩ ⟨inside, meaning⟩
    dsimp only at inside meaning ⊢
    have overflow (step : i.val < scale.val) (tooMuch : UScalarTy.U64.size ≤ m.val * 10) :
        NaturalWord expected (.Err .Malformed) := .overflow (scaled_overflow step meaning tooMuch)
    have finish (stop : scale.val ≤ i.val) : NaturalWord expected (.Ok m) :=
      .fits (scaled_end stop meaning)
    have continued (step : i.val < scale.val) := scaled_step step meaning
    unfold json.scalar.scale_magnitude_loop.body
    mvcgen <;> grind
  · simp only [LoopBound.steps]
    omega

theorem scale_magnitude_iff (mag : Std.U64) (scale : Std.Usize)
    (r : core.result.Result Std.U64 wire.DecodeError) :
    json.scalar.scale_magnitude mag scale = .ok r ↔ NaturalWord (mag.val * 10 ^ scale.val) r := by
  obtain ⟨actual, run, spec⟩ := total (scale_magnitude_spec mag scale) trivial
  rw [run, Result.ok.injEq]
  exact ⟨fun same => same ▸ spec, spec.unique⟩

end AuthzProof.ProtoJson
