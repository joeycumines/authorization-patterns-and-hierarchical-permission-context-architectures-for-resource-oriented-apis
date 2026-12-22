module
public import AuthzProof.Laws

/-! The `google.protobuf.Timestamp` domain and the floor conversion in §3.8
    and `permission_context.proto`. Seconds are signed; nanos count forward
    from the start of that second, including before the epoch. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.Time

def ValidParts (seconds nanos : Int) : Prop :=
  -62135596800 ≤ seconds ∧ seconds ≤ 253402300799 ∧ 0 ≤ nanos ∧ nanos < 1000000000

/-- The invariant on timestamps produced by the Rust API. The generated
    structure also admits raw field values, so consumers require `Valid`. -/
def Valid (t : freshness.Timestamp) : Prop :=
  ValidParts t.seconds.val t.nanos.val

theorem new_of_valid (s : Std.I64) (n : Std.U32) (h : Valid ⟨s, n⟩) :
    freshness.Timestamp.new s n = .ok (some ⟨s, n⟩) := by
  obtain ⟨min, max, _, normalized⟩ := h
  have below : ¬s < (⟨-62135596800, by decide⟩ : Std.I64) := Int.not_lt_of_ge min
  have above : ¬(⟨253402300799, by decide⟩ : Std.I64) < s := Int.not_lt_of_ge max
  have unnormalized : ¬(⟨1000000000, by decide⟩ : Std.U32) ≤ n := by
    change ¬1000000000 ≤ n.val
    change (n.val : Int) < 1000000000 at normalized
    omega
  simp only [freshness.Timestamp.new, below, above, unnormalized, ite_false]

private theorem new_of_invalid (s : Std.I64) (n : Std.U32) (h : ¬Valid ⟨s, n⟩) :
    freshness.Timestamp.new s n = .ok none := by
  unfold freshness.Timestamp.new
  by_cases below : s < (⟨-62135596800, by decide⟩ : Std.I64)
  · rw [ite_eq_left below]
  rw [ite_eq_right below]
  by_cases above : (⟨253402300799, by decide⟩ : Std.I64) < s
  · rw [ite_eq_left above]
  rw [ite_eq_right above]
  have unnormalized : (⟨1000000000, by decide⟩ : Std.U32) ≤ n := by
    change ¬s.val < -62135596800 at below
    change ¬253402300799 < s.val at above
    change ¬ValidParts s.val (n.val : Int) at h
    unfold ValidParts at h
    change 1000000000 ≤ n.val
    omega
  rw [ite_eq_left unnormalized]

theorem new_some_iff (s : Std.I64) (n : Std.U32) (t : freshness.Timestamp) :
    freshness.Timestamp.new s n = .ok (some t) ↔ t = ⟨s, n⟩ ∧ Valid t := by
  by_cases h : Valid ⟨s, n⟩
  · rw [new_of_valid s n h]
    constructor
    · intro returned
      have fields := (Option.some.inj (Result.ok.inj returned)).symm
      exact ⟨fields, fields.symm ▸ h⟩
    · rintro ⟨rfl, _⟩
      rfl
  · rw [new_of_invalid s n h]
    constructor
    · intro returned
      cases returned
    · rintro ⟨rfl, valid⟩
      exact (h valid).elim

theorem new_none_iff (s : Std.I64) (n : Std.U32) :
    freshness.Timestamp.new s n = .ok none ↔ ¬Valid ⟨s, n⟩ := by
  constructor
  · intro returned valid
    rw [new_of_valid s n valid] at returned
    cases returned
  · exact new_of_invalid s n

/-- The outer result always succeeds, including when Rust returns `None`. -/
theorem new_total (s : Std.I64) (n : Std.U32) :
    ∃ t, freshness.Timestamp.new s n = .ok t := by
  by_cases h : Valid ⟨s, n⟩
  · exact ⟨some ⟨s, n⟩, new_of_valid s n h⟩
  · exact ⟨none, (new_none_iff s n).mpr h⟩

theorem new_ne_exhausted (s : Std.I64) (n : Std.U32) :
    freshness.Timestamp.new s n ≠ .exhausted := by
  obtain ⟨_, returned⟩ := new_total s n
  rw [returned]
  intro exhausted
  cases exhausted

/-- Exact representability of signed protobuf components through `new`. -/
theorem wire_iff (s n : Int) :
    (∃ t : freshness.Timestamp, freshness.Timestamp.new t.seconds t.nanos = .ok (some t) ∧
      t.seconds.val = s ∧ (t.nanos.val : Int) = n) ↔ ValidParts s n := by
  constructor
  · rintro ⟨t, made, hs, hn⟩
    have valid := ((new_some_iff t.seconds t.nanos t).mp made).2
    simpa only [Valid, hs, hn] using valid
  · intro valid
    obtain ⟨min, max, nonneg, normalized⟩ := valid
    have secondsFit : -IScalarTy.I64.half ≤ s ∧ s < IScalarTy.I64.half := by
      change -9223372036854775808 ≤ s ∧ s < 9223372036854775808
      omega
    have nanosFit : n.toNat < UScalarTy.U32.size := by
      change n.toNat < 4294967296
      omega
    have castNanos := Int.toNat_of_nonneg nonneg
    let t : freshness.Timestamp := ⟨⟨s, secondsFit⟩, ⟨n.toNat, nanosFit⟩⟩
    have ht : Valid t := by
      change ValidParts s (n.toNat : Int)
      rw [castNanos]
      exact ⟨min, max, nonneg, normalized⟩
    exact ⟨t, new_of_valid t.seconds t.nanos ht, rfl, castNanos⟩

/-- The normalized Rust fraction is representable as protobuf `int32`. -/
theorem nanos_fits_wire (t : freshness.Timestamp) (h : Valid t) :
    ∃ n : Std.I32, n.val = (t.nanos.val : Int) := by
  have normalized := h.2.2
  refine ⟨⟨t.nanos.val, ?_⟩, rfl⟩
  change -2147483648 ≤ (t.nanos.val : Int) ∧ (t.nanos.val : Int) < 2147483648
  omega

theorem seconds (t : freshness.Timestamp) :
    freshness.Timestamp.impl.seconds t = .ok t.seconds := rfl

theorem nanos (t : freshness.Timestamp) :
    freshness.Timestamp.impl.nanos t = .ok t.nanos := rfl

theorem clone (t : freshness.Timestamp) :
    freshness.Timestamp.Insts.CoreCloneClone.clone t = .ok t := rfl

theorem clone_valid {t u : freshness.Timestamp} (h : Valid t)
    (copied : freshness.Timestamp.Insts.CoreCloneClone.clone t = .ok u) : Valid u := by
  rw [clone] at copied
  exact Result.ok.inj copied ▸ h

private theorem fields_eq_iff (a b : freshness.Timestamp) :
    a = b ↔ a.seconds = b.seconds ∧ a.nanos = b.nanos := by
  cases a
  cases b
  simp

theorem eq (a b : freshness.Timestamp) :
    ∃ equal, freshness.Timestamp.Insts.CoreCmpPartialEqTimestamp.eq a b = .ok equal ∧
      (equal = true ↔ a = b) := by
  by_cases h : a.seconds = b.seconds
  · refine ⟨decide (a.nanos = b.nanos), ?_, ?_⟩
    · simp [freshness.Timestamp.Insts.CoreCmpPartialEqTimestamp.eq, h]
    · simp [fields_eq_iff, h]
  · refine ⟨false, ?_, ?_⟩
    · simp [freshness.Timestamp.Insts.CoreCmpPartialEqTimestamp.eq, h]
    · simp [fields_eq_iff, h]

theorem ne (a b : freshness.Timestamp) :
    ∃ unequal, freshness.Timestamp.Insts.CoreCmpPartialEqTimestamp.ne a b = .ok unequal ∧
      (unequal = true ↔ a ≠ b) := by
  obtain ⟨equal, compared, meaning⟩ := eq a b
  refine ⟨!equal, ?_, ?_⟩
  · change (do
      let result ← freshness.Timestamp.Insts.CoreCmpPartialEqTimestamp.eq a b
      return !result) = .ok (!equal)
    simp only [compared, bind_ok]
    rfl
  · cases equal <;> simp_all

theorem assert_fields_are_eq (t : freshness.Timestamp) :
    freshness.Timestamp.Insts.CoreCmpEq.assert_fields_are_eq t = .ok () := rfl

/-- Normalized pairs give a unique representation at nanosecond precision. -/
theorem instant_eq_iff (a b : freshness.Timestamp) (ha : Valid a) (hb : Valid b) :
    a.seconds.val * 1000000000 + a.nanos.val = b.seconds.val * 1000000000 + b.nanos.val ↔
      a = b := by
  constructor
  · intro same
    have an := ha.2.2.2
    have bn := hb.2.2.2
    have sameSeconds : a.seconds.val = b.seconds.val := by omega
    exact (fields_eq_iff a b).mpr ⟨IScalar.val_inj sameSeconds, UScalar.val_inj (by omega)⟩
  · rintro rfl
    rfl

/-- Both signed arithmetic operations fit in `i64`. Unsigned division uses
    a nonzero divisor, and widening its `u32` result to `i64` preserves it. -/
private theorem millis_checked (t : freshness.Timestamp) (h : Valid t) :
    ∃ ms, freshness.Timestamp.as_millis t = .ok ms ∧
      ms.val = t.seconds.val * 1000 + ((t.nanos.val / 1000000 : Nat) : Int) := by
  obtain ⟨min, max, _, normalized⟩ := h
  have productFits : -IScalarTy.I64.half ≤ t.seconds.val * 1000 ∧
      t.seconds.val * 1000 < IScalarTy.I64.half := by
    change -9223372036854775808 ≤ t.seconds.val * 1000 ∧
      t.seconds.val * 1000 < 9223372036854775808
    omega
  let whole : Std.I64 := ⟨t.seconds.val * 1000, productFits⟩
  have product : t.seconds * (⟨1000, by decide⟩ : Std.I64) = Result.ok whole :=
    IScalar.mul_eq_ok_iff.mpr rfl
  let fraction : Std.U32 := ⟨t.nanos.val / 1000000,
    Nat.lt_of_le_of_lt (Nat.div_le_self ..) t.nanos.bound⟩
  have division : t.nanos / (⟨1000000, by decide⟩ : Std.U32) = Result.ok fraction :=
    UScalar.div_eq_ok_iff.mpr ⟨by decide, rfl⟩
  have widened : (UScalar.hcast .I64 fraction).val = ((t.nanos.val / 1000000 : Nat) : Int) :=
    UScalar.hcast_val_of_bits_lt fraction (by decide)
  have fractionBound : t.nanos.val / 1000000 < 1000 := by omega
  have sumFits : -IScalarTy.I64.half ≤ whole.val + (UScalar.hcast .I64 fraction).val ∧
      whole.val + (UScalar.hcast .I64 fraction).val < IScalarTy.I64.half := by
    rw [widened]
    change -9223372036854775808 ≤ t.seconds.val * 1000 + ((t.nanos.val / 1000000 : Nat) : Int) ∧
      t.seconds.val * 1000 + ((t.nanos.val / 1000000 : Nat) : Int) < 9223372036854775808
    omega
  let ms : Std.I64 := ⟨whole.val + (UScalar.hcast .I64 fraction).val, sumFits⟩
  have sum : whole + UScalar.hcast .I64 fraction = Result.ok ms := IScalar.add_eq_ok_iff.mpr rfl
  refine ⟨ms, ?_, ?_⟩
  · simp only [freshness.Timestamp.as_millis, product, division, lift, bind_ok, sum]
  · change t.seconds.val * 1000 + (UScalar.hcast .I64 fraction).val = _
    rw [widened]

theorem millis (t : freshness.Timestamp) (h : Valid t) :
    ∃ ms, freshness.Timestamp.as_millis t = .ok ms ∧
      ms.val = (t.seconds.val * 1000000000 + t.nanos.val) / 1000000 := by
  obtain ⟨ms, returned, value⟩ := millis_checked t h
  refine ⟨ms, returned, value.trans ?_⟩
  have units : t.seconds.val * 1000000000 = (t.seconds.val * 1000) * 1000000 := by omega
  rw [units, Int.add_comm _ (t.nanos.val : Int), Int.add_mul_ediv_right _ _ (by decide)]
  rw [Int.add_comm]
  rfl

/-- An integer is the returned millisecond precisely when it is the lower
    endpoint of the one-millisecond interval containing the instant. -/
theorem millis_floor_iff (t : freshness.Timestamp) (h : Valid t) (ms : Std.I64) :
    freshness.Timestamp.as_millis t = .ok ms ↔
      ms.val * 1000000 ≤ t.seconds.val * 1000000000 + t.nanos.val ∧
      t.seconds.val * 1000000000 + t.nanos.val < (ms.val + 1) * 1000000 := by
  obtain ⟨actual, returned, value⟩ := millis t h
  rw [returned, Result.ok.injEq]
  constructor
  · rintro rfl
    rw [value]
    exact ⟨Int.mul_le_of_le_ediv (by decide) (Int.le_refl _),
      Int.lt_mul_of_ediv_lt (by decide) (Int.lt_add_one_of_le (Int.le_refl _))⟩
  · rintro ⟨lower, upper⟩
    apply IScalar.val_inj
    rw [value]
    exact Int.le_antisymm (Int.le_of_lt_add_one (Int.ediv_lt_of_lt_mul (by decide) upper))
      (Int.le_ediv_of_mul_le (by decide) lower)

theorem millis_range (t : freshness.Timestamp) (h : Valid t) (ms : Std.I64)
    (returned : freshness.Timestamp.as_millis t = .ok ms) :
    -62135596800000 ≤ ms.val ∧ ms.val ≤ 253402300799999 := by
  have floor := (millis_floor_iff t h ms).mp returned
  obtain ⟨min, max, nonneg, normalized⟩ := h
  omega

section Reductions

private theorem reduce_new_bounds :
    freshness.Timestamp.new ⟨-62135596801, by decide⟩ ⟨999999999, by decide⟩ = .ok none ∧
    freshness.Timestamp.new ⟨-62135596800, by decide⟩ ⟨0, by decide⟩ =
      .ok (some ⟨⟨-62135596800, by decide⟩, ⟨0, by decide⟩⟩) ∧
    freshness.Timestamp.new ⟨253402300799, by decide⟩ ⟨999999999, by decide⟩ =
      .ok (some ⟨⟨253402300799, by decide⟩, ⟨999999999, by decide⟩⟩) ∧
    freshness.Timestamp.new ⟨253402300800, by decide⟩ ⟨0, by decide⟩ = .ok none ∧
    freshness.Timestamp.new ⟨0, by decide⟩ ⟨1000000000, by decide⟩ = .ok none :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem reduce_new_scalar_extrema :
    freshness.Timestamp.new ⟨-9223372036854775808, by decide⟩ ⟨0, by decide⟩ = .ok none ∧
    freshness.Timestamp.new ⟨9223372036854775807, by decide⟩ ⟨0, by decide⟩ = .ok none ∧
    freshness.Timestamp.new ⟨0, by decide⟩ ⟨4294967295, by decide⟩ = .ok none :=
  ⟨rfl, rfl, rfl⟩

private theorem reduce_millis_bounds :
    freshness.Timestamp.as_millis ⟨⟨-62135596800, by decide⟩, ⟨0, by decide⟩⟩ =
      .ok ⟨-62135596800000, by decide⟩ ∧
    freshness.Timestamp.as_millis ⟨⟨253402300799, by decide⟩, ⟨999999999, by decide⟩⟩ =
      .ok ⟨253402300799999, by decide⟩ :=
  ⟨rfl, rfl⟩

private theorem reduce_epoch :
    freshness.Timestamp.as_millis ⟨⟨-1, by decide⟩, ⟨999999999, by decide⟩⟩ = .ok ⟨-1, by decide⟩ ∧
    freshness.Timestamp.as_millis ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ = .ok ⟨0, by decide⟩ ∧
    freshness.Timestamp.as_millis ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩ = .ok ⟨0, by decide⟩ :=
  ⟨rfl, rfl, rfl⟩

private theorem reduce_new_then_millis :
    (do
      match ← freshness.Timestamp.new ⟨-1, by decide⟩ ⟨999999999, by decide⟩ with
      | none => return none
      | some t => return some (← freshness.Timestamp.as_millis t)) =
      .ok (some ⟨-1, by decide⟩) := rfl

private theorem reduce_ticks :
    freshness.Timestamp.as_millis ⟨⟨-1, by decide⟩, ⟨998999999, by decide⟩⟩ = .ok ⟨-2, by decide⟩ ∧
    freshness.Timestamp.as_millis ⟨⟨-1, by decide⟩, ⟨999000000, by decide⟩⟩ = .ok ⟨-1, by decide⟩ ∧
    freshness.Timestamp.as_millis ⟨⟨-1, by decide⟩, ⟨999000001, by decide⟩⟩ = .ok ⟨-1, by decide⟩ ∧
    freshness.Timestamp.as_millis ⟨⟨0, by decide⟩, ⟨999999, by decide⟩⟩ = .ok ⟨0, by decide⟩ ∧
    freshness.Timestamp.as_millis ⟨⟨0, by decide⟩, ⟨1000000, by decide⟩⟩ = .ok ⟨1, by decide⟩ ∧
    freshness.Timestamp.as_millis ⟨⟨0, by decide⟩, ⟨1000001, by decide⟩⟩ = .ok ⟨1, by decide⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem reduce_getters_clone_compare :
    let t : freshness.Timestamp := ⟨⟨-1, by decide⟩, ⟨999999999, by decide⟩⟩
    let otherSecond : freshness.Timestamp := ⟨⟨0, by decide⟩, ⟨999999999, by decide⟩⟩
    let otherNano : freshness.Timestamp := ⟨⟨-1, by decide⟩, ⟨999999998, by decide⟩⟩
    let comparison := freshness.Timestamp.Insts.CoreCmpPartialEqTimestamp
    freshness.Timestamp.impl.seconds t = .ok ⟨-1, by decide⟩ ∧
    freshness.Timestamp.impl.nanos t = .ok ⟨999999999, by decide⟩ ∧
    freshness.Timestamp.Insts.CoreCloneClone.clone t = .ok t ∧
    comparison.eq t t = .ok true ∧ comparison.eq t otherSecond = .ok false ∧
    comparison.eq t otherNano = .ok false ∧
    comparison.ne t t = .ok false ∧ comparison.ne t otherNano = .ok true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Reductions

#reduce freshness.Timestamp.new ⟨-62135596801, by decide⟩ ⟨999999999, by decide⟩
#reduce freshness.Timestamp.new ⟨-1, by decide⟩ ⟨999999999, by decide⟩
#reduce freshness.Timestamp.as_millis ⟨⟨-1, by decide⟩, ⟨999999999, by decide⟩⟩

#print axioms freshness.Timestamp.new
#print axioms freshness.Timestamp.impl.seconds
#print axioms freshness.Timestamp.impl.nanos
#print axioms freshness.Timestamp.Insts.CoreCloneClone.clone
#print axioms freshness.Timestamp.Insts.CoreCmpPartialEqTimestamp
#print axioms freshness.Timestamp.Insts.CoreCmpEq.assert_fields_are_eq
#print axioms freshness.Timestamp.as_millis

#print axioms new_of_valid
#print axioms new_some_iff
#print axioms new_none_iff
#print axioms new_total
#print axioms new_ne_exhausted
#print axioms wire_iff
#print axioms nanos_fits_wire
#print axioms seconds
#print axioms nanos
#print axioms clone
#print axioms clone_valid
#print axioms eq
#print axioms ne
#print axioms assert_fields_are_eq
#print axioms instant_eq_iff
#print axioms millis
#print axioms millis_floor_iff
#print axioms millis_range
#print axioms reduce_new_bounds
#print axioms reduce_new_scalar_extrema
#print axioms reduce_millis_bounds
#print axioms reduce_epoch
#print axioms reduce_new_then_millis
#print axioms reduce_ticks
#print axioms reduce_getters_clone_compare

end AuthzProof.Time
