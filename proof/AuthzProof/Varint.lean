module
public import Generated
public import Aeneas.Bounded.ScalarLaws
public import Aeneas.Bounded.CollectionLaws

/-!
§4.2: ordinary protobuf base-128 words. A word ends at its first byte
below 128. The upper nine digits need not be present and a high zero digit
need not have been omitted. The last permitted digit has just one bit.
`Spelling` describes the little-endian numeral from its high part, without
any running product, accumulator or machine arithmetic.
-/

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.Varint

abbrev Word := core.result.Result (Nat × Nat) wire.Error
abbrev Decoded := core.result.Result (Std.Usize × Std.U64) wire.Error
abbrev Bytes := List Std.U8

/-- `Spelling p bytes r` relates the remaining bytes at digit position `p`
    (zero based) to either the consumed width and mathematical value, or the
    exact reason that the input is not a uint64 word. -/
inductive Spelling : Nat → Bytes → Word → Prop
  | last (h : b.val < 128) (valid : p = 9 → b.val ≤ 1) :
      Spelling p (b :: rest) (.Ok (1, b.val))
  | digit (high : Spelling (p + 1) rest (.Ok (n, v))) (space : p < 9) (h : 128 ≤ b.val) :
      Spelling p (b :: rest) (.Ok (n + 1, b.val - 128 + 128 * v))
  | truncated : Spelling p [] (.Err .Truncated)
  | overflow (h : 1 < b.val) : Spelling 9 (b :: rest) (.Err .Overflow)
  | invalid (high : Spelling (p + 1) rest (.Err e)) (space : p < 9) (h : 128 ≤ b.val) :
      Spelling p (b :: rest) (.Err e)

theorem Spelling.unique {p bs r s} (a : Spelling p bs r) (b : Spelling p bs s) : r = s := by
  induction a generalizing s with
  | truncated => cases b; rfl
  | last h valid =>
    cases b with
    | last => rfl
    | overflow => have := valid rfl; omega
    | _ => omega
  | overflow h =>
    cases b with
    | overflow => rfl
    | last _ valid => have := valid rfl; omega
    | _ => omega
  | digit high space h ih =>
    cases b with
    | digit high' _ _ => cases ih high'; rfl
    | invalid high' _ _ => cases ih high'
    | _ => omega
  | invalid high space h ih =>
    cases b with
    | digit high' _ _ => cases ih high'
    | invalid high' _ _ => cases ih high'; rfl
    | _ => omega

theorem Spelling.consumption {p bs n v} (word : Spelling p bs (.Ok (n, v))) (hp : p < 10) :
    0 < n ∧ n ≤ bs.length ∧ p + n ≤ 10 := by
  induction bs generalizing p n v with
  | nil => cases word
  | cons b bs ih =>
    cases word with
    | last => simp; omega
    | digit high _ _ =>
      have := ih high (by omega)
      simp only [List.length_cons]
      omega

private abbrev State := Std.Usize × Std.U64 × Std.U64
private abbrev body (input : Slice Std.U8) : State → Result (ControlFlow State Decoded) :=
  fun (width, place, value) => wire.varint_loop.body input width place value

-- The suffix contributes only the high part. This relation keeps the
-- translation's ordinary error constructor distinct from a backend fault.
private inductive Represents (p base low : Nat) : Word → Decoded → Prop
  | number {n v} {width : Std.Usize} {value : Std.U64}
      (hw : width.val = p + n) (hv : value.val = low + v * base) :
      Represents p base low (.Ok (n, v)) (.Ok (width, value))
  | refusal : Represents p base low (.Err e) (.Err e)

private theorem room (width : Std.Usize) (base low : Std.U64) (b : Std.U8)
    (w : width.val < 10) (power : base.val = 128 ^ width.val) (lo : low.val < base.val)
    (last : width.val = 9 → b.val ≤ 1) :
    low.val + b.val % 128 * base.val < UScalarTy.U64.size := by
  change low.val + b.val % 128 * base.val < 18446744073709551616
  by_cases h : width.val = 9
  · have lim := last h
    rw [h] at power
    have : base.val = 9223372036854775808 := power
    rw [this, Nat.mod_eq_of_lt (show b.val < 128 by omega)]
    omega
  · have digits := Nat.mod_lt b.val (show 0 < 128 by decide)
    have bound : base.val ≤ 72057594037927936 := by
      rw [power]
      exact Nat.pow_le_pow_right (by decide : 0 < 128) (show width.val ≤ 8 by omega)
    have := Nat.mul_le_mul_right base.val (show b.val % 128 ≤ 127 by omega)
    omega

private theorem run (input : Slice Std.U8) (bs : Bytes) (width : Std.Usize) (base low : Std.U64)
    (suffix : input.val.drop width.val = bs)
    (w : width.val < 10) (power : base.val = 128 ^ width.val) (lo : low.val < base.val) :
    ∃ steps word answer, steps ≤ bs.length + 1 ∧
      Spelling width.val bs word ∧ Represents width.val base.val low.val word answer ∧
      Runs (body input) (width, base, low) steps (.ok answer) := by
  induction bs generalizing width base low with
  | nil =>
    have endOfInput : ¬width < input.len := by
      change ¬width.val < input.len.val
      rw [input.len_val]; exact Nat.not_lt_of_ge (List.drop_eq_nil_iff.mp suffix)
    exact ⟨1, _, _, Nat.le_refl _, .truncated, .refusal, .done
      (by simp only [body, wire.varint_loop.body, ite_eq_right endOfInput])⟩
  | cons b rest ih =>
    have fits : width.val < input.val.length := by
      apply Nat.lt_of_not_ge
      intro h
      rw [List.drop_eq_nil_iff.mpr h] at suffix
      contradiction
    have within : width < input.len := by
      change width.val < input.len.val; simpa using fits
    rw [List.drop_eq_getElem_cons fits, List.cons.injEq] at suffix
    have read : input.index_usize width = .ok b :=
      (Slice.index_usize_of_lt _ _ fits).trans (congrArg Result.ok suffix.1)
    by_cases last : width.val = 9 → b.val ≤ 1
    case neg =>
      have w9 : width.val = 9 := by omega
      have h : 1 < b.val := by omega
      have hw : width = ⟨9, by decide⟩ := UScalar.val_inj w9
      refine ⟨1, .Err .Overflow, _, by omega, w9 ▸ .overflow h, .refusal, .done ?_⟩
      simp only [body, wire.varint_loop.body, ite_eq_left within, read, bind_ok]
      simp only [hw, ↓reduceIte,
        show b > (⟨1, by decide⟩ : Std.U8) from h]
    have safe := room width base low b w power lo last
    have next_lt : width.val + 1 < UScalarTy.Usize.size := by
      change width.val + 1 < 18446744073709551616
      omega
    let next : Std.Usize := ⟨width.val + 1, next_lt⟩
    let sum : Std.U64 := ⟨low.val + b.val % 128 * base.val, safe⟩
    let digit : Std.U8 := ⟨b.val % 128, Nat.lt_of_le_of_lt (Nat.mod_le ..) b.bound⟩
    let term : Std.U64 := ⟨b.val % 128 * base.val, by omega⟩
    have hm : b % (⟨128, by decide⟩ : Std.U8) = Result.ok digit :=
      UScalar.mod_eq_ok_iff.mpr ⟨by decide, rfl⟩
    have hp : UScalar.cast .U64 digit * base = Result.ok term := by
      apply UScalar.mul_eq_ok_iff.mpr
      rw [UScalar.cast_val_of_bits_le _ (by decide : UScalarTy.U8.bits ≤ UScalarTy.U64.bits)]
    have ha : low + term = Result.ok sum := UScalar.add_eq_ok_iff.mpr rfl
    have hw : width + (⟨1, by decide⟩ : Std.Usize) = Result.ok next :=
      UScalar.add_eq_ok_iff.mpr rfl
    have not_over : width = (⟨9, by decide⟩ : Std.Usize) →
        ¬ b > (⟨1, by decide⟩ : Std.U8) := by
      intro h
      exact Nat.not_lt_of_ge (last (congrArg UScalar.val h))
    by_cases small : b.val < 128
    · refine ⟨1, .Ok (1, b.val), .Ok (next, sum), by omega, .last small last,
        .number rfl ?_, .done ?_⟩
      · simp only [sum, Nat.mod_eq_of_lt small]
      · have lt : b < (⟨128, by decide⟩ : Std.U8) := small
        by_cases nine : width = (⟨9, by decide⟩ : Std.Usize)
        · have stop := not_over nine
          simp only [body, wire.varint_loop.body, ite_eq_left within, read, bind_ok]
          rw [ite_eq_left nine, ite_eq_right stop]
          simp only [hm, bind_ok, lift, hp, ha, hw, ite_eq_left lt]
        · simp only [body, wire.varint_loop.body, ite_eq_left within, read, bind_ok, ite_eq_right nine,
            hm, lift, hp, ha, hw, ite_eq_left lt]
    · have space : width.val < 9 := by omega
      have increased : base.val * 128 < UScalarTy.U64.size := by
        rw [power, ← Nat.pow_succ]
        exact Nat.lt_of_le_of_lt
          (Nat.pow_le_pow_right (by decide : 0 < 128) (show width.val + 1 ≤ 9 by omega))
          (by decide)
      let larger : Std.U64 := ⟨base.val * 128, increased⟩
      have hl : base * (⟨128, by decide⟩ : Std.U64) = Result.ok larger :=
        UScalar.mul_eq_ok_iff.mpr rfl
      have hsum : sum.val < larger.val := by
        have hmod := Nat.mod_lt b.val (by decide : 0 < 128)
        have := Nat.mul_le_mul_right base.val (show b.val % 128 ≤ 127 by omega)
        dsimp [larger, sum]
        omega
      obtain ⟨steps, word, answer, count, spelling, rep, run'⟩ :=
        ih next larger sum suffix.2 (show width.val + 1 < 10 by omega)
          (by simp [larger, next, power, Nat.pow_succ]) hsum
      have cont : body input (width, base, low) =
          .ok (.cont (next, larger, sum)) := by
        have nine : width ≠ (⟨9, by decide⟩ : Std.Usize) := by
          intro h
          have : width.val = 9 := congrArg UScalar.val h
          omega
        have lt : ¬ b < (⟨128, by decide⟩ : Std.U8) := small
        simp only [body, wire.varint_loop.body, ite_eq_left within, read, bind_ok, ite_eq_right nine,
          hm, lift, hp, ha, hw, ite_eq_right lt, hl]
      have digit_hi : 128 ≤ b.val := Nat.le_of_not_gt small
      have steps_le : steps + 1 ≤ (b :: rest).length + 1 := Nat.succ_le_succ count
      cases rep with
      | refusal =>
        exact ⟨_, _, _, steps_le, .invalid spelling space digit_hi, .refusal, .cont cont run'⟩
      | @number n v outWidth outVal hw' hv' =>
        refine ⟨_, _, _, steps_le, .digit spelling space digit_hi, .number ?_ ?_, .cont cont run'⟩
        · simp only [next] at hw'
          omega
        · have byte_range : b.val < 256 := b.bound
          have digit_val : b.val % 128 = b.val - 128 := by
            rw [Nat.mod_eq_sub_mod digit_hi, Nat.mod_eq_of_lt (by omega)]
          rw [hv']
          simp only [sum, larger, digit_val, Nat.add_mul, Nat.add_assoc]
          rw [Nat.mul_comm 128, Nat.mul_assoc, Nat.mul_comm 128]

/-- Denotation of a machine result, with no arithmetic on the bounded type. -/
def Meaning (xs : Bytes) (result : Decoded) : Prop :=
  match result with
  | .Ok (width, value) => Spelling 0 xs (.Ok (width.val, value.val))
  | .Err e => Spelling 0 xs (.Err e)

theorem total (input : Slice Std.U8) :
    ∃ answer, wire.varint input = .ok answer ∧ Meaning input.val answer := by
  obtain ⟨_, word, answer, bound, spelling, rep, execution⟩ :=
    run input input.val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ rfl (by decide) rfl (by decide)
  refine ⟨answer, execution.iterate_eq (Nat.le_trans bound input.bound), ?_⟩
  cases rep with
  | refusal => exact spelling
  | number hw hv =>
    simp only [Meaning, hw, hv, Nat.zero_add, Nat.mul_one]
    exact spelling

theorem exact_result (input : Slice Std.U8) (answer : Decoded) :
    wire.varint input = .ok answer ↔ Meaning input.val answer := by
  obtain ⟨actual, done, spec⟩ := total input
  rw [done, Result.ok.injEq]
  constructor
  · rintro rfl; exact spec
  · intro h
    cases actual <;> cases answer <;> simp only [Meaning] at spec h
    · have eq := spec.unique h
      simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at eq
      exact congrArg core.result.Result.Ok
        (Prod.ext (UScalar.val_inj eq.1) (UScalar.val_inj eq.2))
    · cases spec.unique h
    · cases spec.unique h
    · cases spec.unique h; rfl

theorem maximum :
    wire.varint (Str.ofBytes [255,255,255,255,255,255,255,255,255,1]).bytes =
      .ok (.Ok (⟨10, by decide⟩, ⟨18446744073709551615, by decide⟩)) := rfl

theorem above_maximum :
    wire.varint (Str.ofBytes [128,128,128,128,128,128,128,128,128,2]).bytes =
      .ok (.Err .Overflow) := rfl

theorem redundant_high_zero :
    wire.varint (Str.ofBytes [128,0,8]).bytes =
      .ok (.Ok (⟨2, by decide⟩, ⟨0, by decide⟩)) := rfl

theorem incomplete : wire.varint (Str.ofBytes [128]).bytes = .ok (.Err .Truncated) := rfl

end AuthzProof.Varint
