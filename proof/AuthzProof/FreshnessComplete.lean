module
import Lean
public import AuthzProof.FreshnessLaws
public import AuthzProof.Time
public import AuthzProof.Utf8

/-! Complete public freshness laws (§3.8).

This module is isolated from the existing law files.  It reuses the
timestamp laws from `AuthzProof.Time` and `AuthzProof.Freshness` and closes
the remaining public freshness API laws for arbitrary translated inputs.
Where the bounded model admits a live slice so large that a checked
addition or vector growth can overflow the 64-bit length, the theorem names
that explicit capacity/arithmetic premise rather than hiding it. -/

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.FreshnessComplete
open AuthzProof

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

-- ---------------------------------------------------------------------------
-- Common helpers.

private theorem usize_size_eq : UScalarTy.Usize.size = 18446744073709551616 := rfl

private theorem u8_eq_iff_val (a : Std.U8) (n : Nat) (p : n < UScalarTy.U8.size) :
    a = (⟨n, p⟩ : Std.U8) ↔ a.val = n := by
  constructor
  · intro h; exact congrArg UScalar.val h
  · intro h; exact UScalar.val_inj h

private theorem u8_val_eq (n : Nat) (h : n < UScalarTy.U8.size) :
    (⟨n, h⟩ : Std.U8).val = n := rfl

private theorem nat_lt_u8_size {n : Nat} (h : n < 256) : n < UScalarTy.U8.size := by
  change n < 256
  exact h

private abbrev u8 (n : Nat) (h : n < UScalarTy.U8.size := by decide) : Std.U8 := ⟨n, h⟩

private theorem u8_le_iff_val (a b : Std.U8) : (a ≤ b) ↔ a.val ≤ b.val := Iff.rfl

private theorem add_one_ok (i : Std.Usize) (h : i.val + 1 < UScalarTy.Usize.size) :
    i + (⟨1, by decide⟩ : Std.Usize) = Result.ok ⟨i.val + 1, h⟩ :=
  UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) h

private theorem add_two_ok (i : Std.Usize) (h : i.val + 2 < UScalarTy.Usize.size) :
    i + (⟨2, by decide⟩ : Std.Usize) = Result.ok ⟨i.val + 2, h⟩ :=
  UScalar.add_of_lt i (⟨2, by decide⟩ : Std.Usize) h

private theorem loop_done_pos {σ α : Type} [LoopBound σ]
    (body : σ → Result (ControlFlow σ α)) (x : σ) (y : α)
    (h : body x = .ok (.done y)) (hpos : 0 < LoopBound.steps x) :
    loop body x = .ok y := by
  have hpos' : LoopBound.steps x = (LoopBound.steps x - 1) + 1 := by omega
  unfold loop
  rw [hpos']
  simp [iterate, h]

-- ---------------------------------------------------------------------------
-- Timestamp: reuse and package the complete laws from Time/Freshness.

theorem timestamp_new_total (s : Std.I64) (n : Std.U32) :
    ∃ o, freshness.Timestamp.new s n = .ok o := by
  obtain ⟨o, h⟩ := Time.new_total s n
  exact ⟨o, h⟩

theorem timestamp_new_exact (s : Std.I64) (n : Std.U32) (o : Option freshness.Timestamp) :
    freshness.Timestamp.new s n = .ok o ↔
      (o = none ∧ ¬ Time.Valid ⟨s, n⟩) ∨
      (∃ t, o = some t ∧ t = ⟨s, n⟩ ∧ Time.Valid t) := by
  by_cases h : Time.Valid ⟨s, n⟩
  · rw [Time.new_of_valid s n h]
    constructor
    · intro e; cases e; exact .inr ⟨_, rfl, rfl, h⟩
    · rintro (⟨rfl, hn⟩ | ⟨t, rfl, ht, valid⟩)
      · exact (hn h).elim
      · rw [ht]
  · rw [Time.new_none_iff s n |>.mpr h]
    constructor
    · intro e; cases e; exact .inl ⟨rfl, h⟩
    · rintro (⟨rfl, _⟩ | ⟨t, rfl, ht, valid⟩)
      · rfl
      · rw [ht] at valid
        rw [ht]
        exact (h valid).elim

theorem timestamp_seconds (t : freshness.Timestamp) :
    freshness.Timestamp.impl.seconds t = .ok t.seconds := Time.seconds t

theorem timestamp_nanos (t : freshness.Timestamp) :
    freshness.Timestamp.impl.nanos t = .ok t.nanos := Time.nanos t

theorem timestamp_seconds_exact (t : freshness.Timestamp) (s : Std.I64) :
    freshness.Timestamp.impl.seconds t = .ok s ↔ s = t.seconds := by
  rw [Time.seconds]
  constructor
  · intro h; exact (Result.ok.inj h).symm
  · intro h; subst h; rfl

theorem timestamp_nanos_exact (t : freshness.Timestamp) (n : Std.U32) :
    freshness.Timestamp.impl.nanos t = .ok n ↔ n = t.nanos := by
  rw [Time.nanos]
  constructor
  · intro h; exact (Result.ok.inj h).symm
  · intro h; subst h; rfl

theorem timestamp_millis_total (t : freshness.Timestamp) (h : Time.Valid t) :
    ∃ ms, freshness.Timestamp.millis t = .ok ms :=
  let ⟨ms, eq, _⟩ := Time.millis t h
  ⟨ms, eq⟩

theorem timestamp_millis_exact (t : freshness.Timestamp) (h : Time.Valid t)
    (ms : Std.I64) :
    freshness.Timestamp.millis t = .ok ms ↔
      ms.val = (t.seconds.val * 1000000000 + t.nanos.val) / 1000000 := by
  obtain ⟨actual, eq, value⟩ := Time.millis t h
  rw [eq, Result.ok.injEq]
  constructor
  · intro e; subst e; exact value
  · intro e; apply IScalar.val_inj; exact value.trans e.symm

theorem timestamp_earlier_total (a b : freshness.Timestamp) :
    ∃ t, freshness.Timestamp.earlier a b = .ok t ∧
      ((Freshness.EarlierInstant a b ∧ t = a) ∨ (¬ Freshness.EarlierInstant a b ∧ t = b)) :=
  Freshness.earlier_total a b

theorem timestamp_earlier_exact (a b t : freshness.Timestamp) :
    freshness.Timestamp.earlier a b = .ok t ↔
      (Freshness.EarlierInstant a b ∧ t = a) ∨
        (¬ Freshness.EarlierInstant a b ∧ t = b) := by
  obtain ⟨r, hr, iff⟩ := Freshness.less_than_iff a b
  unfold freshness.Timestamp.earlier
  rw [hr]
  simp only [bind_ok]
  cases r with
  | false =>
    have hnot : ¬ Freshness.EarlierInstant a b := fun h => Bool.false_ne_true (iff.mpr h)
    simp only [Bool.false_eq_true, ite_false, Result.ok.injEq]
    constructor
    · intro e; subst e; exact .inr ⟨hnot, rfl⟩
    · rintro (⟨hh, _⟩ | ⟨_, rfl⟩)
      · exact (hnot hh).elim
      · rfl
  | true =>
    have h : Freshness.EarlierInstant a b := iff.mp rfl
    simp only [ite_true, Result.ok.injEq]
    constructor
    · intro e; subst e; exact .inl ⟨h, rfl⟩
    · rintro (⟨_, rfl⟩ | ⟨hh, _⟩)
      · rfl
      · exact (hh h).elim

theorem timestamp_is_expired_at_total (expires now : freshness.Timestamp) :
    ∃ b, freshness.Timestamp.is_expired_at expires now = .ok b := by
  obtain ⟨b, h, _⟩ := Freshness.is_expired_at_iff expires now
  exact ⟨b, h⟩

theorem timestamp_is_expired_at_exact (expires now : freshness.Timestamp) (b : Bool) :
    freshness.Timestamp.is_expired_at expires now = .ok b ↔
      (b = true ↔ ¬ Freshness.EarlierInstant now expires) := by
  obtain ⟨actual, eq, iff⟩ := Freshness.is_expired_at_iff expires now
  rw [eq, Result.ok.injEq]
  cases actual <;> cases b <;> simp_all

theorem timestamp_new_never_exhausted (s : Std.I64) (n : Std.U32) :
    freshness.Timestamp.new s n ≠ .exhausted :=
  Time.new_ne_exhausted s n

theorem timestamp_earlier_never_exhausted (a b : freshness.Timestamp) :
    freshness.Timestamp.earlier a b ≠ .exhausted := by
  obtain ⟨t, h, _⟩ := Freshness.earlier_total a b
  rw [h]; intro e; cases e

theorem timestamp_is_expired_at_never_exhausted (a b : freshness.Timestamp) :
    freshness.Timestamp.is_expired_at a b ≠ .exhausted := by
  obtain ⟨r, h, _⟩ := Freshness.is_expired_at_iff a b
  rw [h]; intro e; cases e

-- ---------------------------------------------------------------------------
-- Byte predicates.

/-- Exact ASCII decimal digit predicate. -/
def IsAsciiDigit (b : Std.U8) : Prop := 48 ≤ b.val ∧ b.val ≤ 57

instance (b : Std.U8) : Decidable (IsAsciiDigit b) := by
  unfold IsAsciiDigit; infer_instance

theorem is_ascii_digit_exact (byte : Std.U8) :
    freshness.is_ascii_digit byte = .ok (decide (IsAsciiDigit byte)) := by
  unfold freshness.is_ascii_digit IsAsciiDigit
  by_cases hlo : (⟨48, by decide⟩ : Std.U8) ≤ byte
  · have hval : 48 ≤ byte.val := hlo
    simp only [hlo, ite_true]
    by_cases hhi : byte ≤ (⟨57, by decide⟩ : Std.U8)
    · have hle : byte.val ≤ 57 := hhi
      have : decide (48 ≤ byte.val ∧ byte.val ≤ 57) = true := decide_eq_true ⟨hval, hle⟩
      simp only [hhi, this, decide_true]
    · have hgt : ¬ byte.val ≤ 57 := hhi
      have : decide (48 ≤ byte.val ∧ byte.val ≤ 57) = false := decide_eq_false (by omega)
      simp only [hhi, this, decide_false]
  · have hlt : ¬ 48 ≤ byte.val := hlo
    have : decide (48 ≤ byte.val ∧ byte.val ≤ 57) = false := decide_eq_false (by omega)
    simp only [hlo, ite_false, this]

theorem is_ascii_digit_true_iff (byte : Std.U8) :
    freshness.is_ascii_digit byte = .ok true ↔ IsAsciiDigit byte := by
  rw [is_ascii_digit_exact]; simp

theorem is_ascii_digit_total (byte : Std.U8) :
    ∃ b, freshness.is_ascii_digit byte = .ok b :=
  ⟨_, is_ascii_digit_exact byte⟩

theorem max_safe_exact :
    freshness.max_safe = .ok (⟨9007199254740991, by decide⟩ : Std.U64) := rfl

theorem max_safe_total : ∃ v, freshness.max_safe = .ok v := ⟨_, max_safe_exact⟩

/-- Raw byte at an index, when present. -/
def byteVal? (bytes : List Std.U8) (i : Nat) : Option Nat :=
  (bytes[i]?).map UScalar.val

/-- U+2000..U+200A continuation range on the optional third byte. -/
def Range2000 (o : Option Nat) : Prop :=
  match o with
  | none => False
  | some x => 128 ≤ x ∧ x ≤ 138

instance (o : Option Nat) : Decidable (Range2000 o) := by
  cases o with
  | none => unfold Range2000; exact isFalse (by intro h; cases h)
  | some x => unfold Range2000; infer_instance

@[simp] theorem range2000_none : ¬ Range2000 none := by
  unfold Range2000; simp

@[simp] theorem range2000_some (x : Nat) :
    Range2000 (some x) ↔ 128 ≤ x ∧ x ≤ 138 := by
  unfold Range2000; simp

/-- The exact §3.8 forbidden-authority set at one byte position.  Optional
    next bytes make truncated and malformed UTF-8 suffixes explicit. -/
def ForbiddenByte (b : Nat) (n1 n2 : Option Nat) : Prop :=
  b = 58 ∨ b = 9 ∨ b = 10 ∨ b = 11 ∨ b = 12 ∨ b = 13 ∨ b = 32 ∨
  (b = 194 ∧ n1 = some 160) ∨
  (b = 225 ∧ n1 = some 154 ∧ n2 = some 128) ∨
  (b = 226 ∧ n1 = some 128 ∧
    (Range2000 n2 ∨ n2 = some 168 ∨ n2 = some 169 ∨ n2 = some 175)) ∨
  (b = 226 ∧ n1 = some 129 ∧ n2 = some 159) ∨
  (b = 227 ∧ n1 = some 128 ∧ n2 = some 128) ∨
  (b = 239 ∧ n1 = some 187 ∧ n2 = some 191)

instance (b : Nat) (n1 n2 : Option Nat) : Decidable (ForbiddenByte b n1 n2) := by
  unfold ForbiddenByte
  infer_instance

/-- Exact forbidden predicate on a byte list at one position. -/
def ForbiddenAt (bytes : List Std.U8) (i : Nat) : Prop :=
  match byteVal? bytes i with
  | none => False
  | some b => ForbiddenByte b (byteVal? bytes (i + 1)) (byteVal? bytes (i + 2))

instance (bytes : List Std.U8) (i : Nat) : Decidable (ForbiddenAt bytes i) := by
  unfold ForbiddenAt
  split <;> infer_instance

/-- Authority bytes are nonempty and contain no forbidden position. -/
def AuthorityValid (bytes : List Std.U8) : Prop :=
  bytes ≠ [] ∧ ∀ i, i < bytes.length → ¬ ForbiddenAt bytes i

-- ---------------------------------------------------------------------------
-- Exact forbidden-byte check on arbitrary bytes, including truncation.

private theorem byteVal?_getElem (bytes : List Std.U8) (j : Nat)
    (hj : j < bytes.length) :
    byteVal? bytes j = some (bytes[j]'hj).val := by
  unfold byteVal?
  rw [List.getElem?_eq_getElem hj]
  rfl

private theorem byteVal?_none (bytes : List Std.U8) (j : Nat)
    (hj : bytes.length ≤ j) :
    byteVal? bytes j = none := by
  unfold byteVal?
  rw [List.getElem?_eq_none hj]
  rfl

@[simp] private theorem byteVal?_eq_none_iff (bytes : List Std.U8) (j : Nat) :
    byteVal? bytes j = none ↔ bytes.length ≤ j := by
  unfold byteVal?
  rw [Option.map_eq_none_iff]
  exact List.getElem?_eq_none_iff

private theorem is_forbidden_authority_at_ok (bytes : Slice Std.U8) (i : Std.Usize)
    (hi : i.val < bytes.val.length)
    (h2 : i.val + 2 < UScalarTy.Usize.size) :
    freshness.is_forbidden_authority_at bytes i =
      .ok (decide (ForbiddenAt bytes.val i.val)) := by
  unfold freshness.is_forbidden_authority_at
  rw [Slice.index_usize_of_lt bytes i hi]
  simp only [bind_ok]
  generalize hbdef : (bytes.val[i.val]'hi) = b
  let i1 : Std.Usize := ⟨i.val + 1, by
    change i.val + 1 < UScalarTy.Usize.size
    omega⟩
  let i2 : Std.Usize := ⟨i.val + 2, h2⟩
  have hadd1 : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok i1 :=
    UScalar.add_of_lt i _ (by change i.val + 1 < UScalarTy.Usize.size; omega)
  have hadd2 : i + (⟨2, by decide⟩ : Std.Usize) = Result.ok i2 := by
    have h2' : i.val + (⟨2, by decide⟩ : Std.Usize).val < UScalarTy.Usize.size := by
      change i.val + 2 < UScalarTy.Usize.size; exact h2
    exact UScalar.add_of_lt i (⟨2, by decide⟩ : Std.Usize) h2' 
  simp only [hadd1, hadd2, bind_ok]
  have hb0 : byteVal? bytes.val i.val = some b.val := by
    rw [byteVal?_getElem bytes.val i.val hi]
    exact congrArg (fun x : Std.U8 => some x.val) hbdef
  by_cases h2lt : i2.val < bytes.val.length
  · have hi1 : i1.val < bytes.val.length := by
      change i.val + 1 < bytes.val.length
      change i.val + 2 < bytes.val.length at h2lt
      omega
    have hidx1 : Slice.index_usize bytes i1 = .ok (bytes.val[i1.val]'hi1) :=
      Slice.index_usize_of_lt bytes i1 hi1
    have hidx2 : Slice.index_usize bytes i2 = .ok (bytes.val[i2.val]'h2lt) :=
      Slice.index_usize_of_lt bytes i2 h2lt
    have hlt1 : i1 < bytes.len := by show i1.val < bytes.val.length; exact hi1
    have hnot2 : ¬ (bytes.len ≤ i2) := by
      show ¬ bytes.val.length ≤ i2.val; omega
    have hb1 : byteVal? bytes.val (i.val + 1) = some (bytes.val[i1.val]'hi1).val := by
      change byteVal? bytes.val i1.val = _
      exact byteVal?_getElem bytes.val i1.val hi1
    have hb2 : byteVal? bytes.val (i.val + 2) = some (bytes.val[i2.val]'h2lt).val := by
      change byteVal? bytes.val i2.val = _
      exact byteVal?_getElem bytes.val i2.val h2lt
    simp only [hidx1, hidx2, bind_ok, hlt1, hnot2, ite_true, ite_false,
      u8_eq_iff_val, u8_le_iff_val]
    simp only [ForbiddenAt, hb0, hb1, hb2]
    generalize hx1 : (bytes.val[i1.val]'hi1).val = x1
    generalize hx2 : (bytes.val[i2.val]'h2lt).val = x2
    by_cases h58 : b.val = 58
    · simp [h58, ForbiddenByte]
    by_cases h9 : b.val = 9
    · simp [h58, h9, ForbiddenByte]
    by_cases h10 : b.val = 10
    · simp [h58, h9, h10, ForbiddenByte]
    by_cases h11 : b.val = 11
    · simp [h58, h9, h10, h11, ForbiddenByte]
    by_cases h12 : b.val = 12
    · simp [h58, h9, h10, h11, h12, ForbiddenByte]
    by_cases h13 : b.val = 13
    · simp [h58, h9, h10, h11, h12, h13, ForbiddenByte]
    by_cases h32 : b.val = 32
    · simp [h58, h9, h10, h11, h12, h13, h32, ForbiddenByte]
    by_cases h194 : b.val = 194
    · by_cases hx : x1 = 160 <;> simp [h58, h9, h10, h11, h12, h13, h32, h194,
        hx, ForbiddenByte]
    by_cases h225 : b.val = 225
    · by_cases hx1 : x1 = 154 <;> by_cases hx2 : x2 = 128 <;>
        simp [h58, h9, h10, h11, h12, h13, h32, h194, h225, hx1, hx2, ForbiddenByte]
    by_cases h226 : b.val = 226
    · by_cases hx1128 : x1 = 128
      · by_cases hr1 : 128 ≤ x2
        · by_cases hr2 : x2 ≤ 138
          · simp [h58, h9, h10, h11, h12, h13, h32, h194, h225, h226,
              hx1128, hr1, hr2, ForbiddenByte, Range2000] <;> try omega
          · by_cases h168 : x2 = 168 <;> by_cases h169 : x2 = 169 <;>
              by_cases h175 : x2 = 175 <;>
              by_cases h129 : x1 = 129 <;> by_cases h159 : x2 = 159 <;>
              simp [h58, h9, h10, h11, h12, h13, h32, h194, h225, h226,
                hx1128, hr1, hr2, h168, h169, h175, h129, h159, ForbiddenByte, Range2000] <;> try omega
        · by_cases h168 : x2 = 168 <;> by_cases h169 : x2 = 169 <;>
            by_cases h175 : x2 = 175 <;>
            by_cases h129 : x1 = 129 <;> by_cases h159 : x2 = 159 <;>
            simp [h58, h9, h10, h11, h12, h13, h32, h194, h225, h226,
              hx1128, hr1, h168, h169, h175, h129, h159, ForbiddenByte, Range2000] <;> try omega
      · by_cases h129 : x1 = 129
        · by_cases h159 : x2 = 159 <;>
            simp [h58, h9, h10, h11, h12, h13, h32, h194, h225, h226,
              hx1128, h129, h159, ForbiddenByte, Range2000] <;> try omega
        · simp [h58, h9, h10, h11, h12, h13, h32, h194, h225, h226,
            hx1128, h129, ForbiddenByte, Range2000] <;> try omega
    by_cases h227 : b.val = 227
    · by_cases hx1 : x1 = 128 <;> by_cases hx2 : x2 = 128 <;>
        simp [h58, h9, h10, h11, h12, h13, h32, h194, h225, h226, h227,
          hx1, hx2, ForbiddenByte]
    by_cases h239 : b.val = 239
    · by_cases hx1 : x1 = 187 <;> by_cases hx2 : x2 = 191 <;>
        simp [h58, h9, h10, h11, h12, h13, h32, h194, h225, h226, h227, h239,
          hx1, hx2, ForbiddenByte]
    · simp [h58, h9, h10, h11, h12, h13, h32, h194, h225, h226, h227, h239,
        ForbiddenByte]
  · by_cases h1lt : i1.val < bytes.val.length
    · have hidx1 : Slice.index_usize bytes i1 = .ok (bytes.val[i1.val]'h1lt) :=
        Slice.index_usize_of_lt bytes i1 h1lt
      have hlt1 : i1 < bytes.len := by show i1.val < bytes.val.length; exact h1lt
      have hge2 : bytes.len ≤ i2 := by
        show bytes.val.length ≤ i2.val
        exact Nat.le_of_not_gt h2lt
      have hb1 : byteVal? bytes.val (i.val + 1) = some (bytes.val[i1.val]'h1lt).val := by
        change byteVal? bytes.val i1.val = _
        exact byteVal?_getElem bytes.val i1.val h1lt
      have hb2none : byteVal? bytes.val (i.val + 2) = none := by
        change byteVal? bytes.val i2.val = none
        exact byteVal?_none bytes.val i2.val hge2
      simp only [hidx1, bind_ok, hlt1, hge2, ite_true, ite_false,
        u8_eq_iff_val, u8_le_iff_val]
      simp only [ForbiddenAt, hb0, hb1, hb2none]
      generalize hx1 : (bytes.val[i1.val]'h1lt).val = x1
      by_cases h58 : b.val = 58
      · simp [h58, ForbiddenByte]
      by_cases h9 : b.val = 9
      · simp [h58, h9, ForbiddenByte]
      by_cases h10 : b.val = 10
      · simp [h58, h9, h10, ForbiddenByte]
      by_cases h11 : b.val = 11
      · simp [h58, h9, h10, h11, ForbiddenByte]
      by_cases h12 : b.val = 12
      · simp [h58, h9, h10, h11, h12, ForbiddenByte]
      by_cases h13 : b.val = 13
      · simp [h58, h9, h10, h11, h12, h13, ForbiddenByte]
      by_cases h32 : b.val = 32
      · simp [h58, h9, h10, h11, h12, h13, h32, ForbiddenByte]
      by_cases h194 : b.val = 194
      · by_cases hx1 : x1 = 160 <;> simp [h58, h9, h10, h11, h12, h13, h32,
          h194, hx1, ForbiddenByte]
      · simp [h58, h9, h10, h11, h12, h13, h32, h194, ForbiddenByte]
    · have hnot1 : ¬ (i1 < bytes.len) := by
        show ¬ i1.val < bytes.val.length; exact h1lt
      have hge2 : bytes.len ≤ i2 := by
        show bytes.val.length ≤ i2.val
        exact Nat.le_of_not_gt h2lt
      have hb1none : byteVal? bytes.val (i.val + 1) = none := by
        change byteVal? bytes.val i1.val = none
        exact byteVal?_none bytes.val i1.val (Nat.le_of_not_gt h1lt)
      have hb2none : byteVal? bytes.val (i.val + 2) = none := by
        change byteVal? bytes.val i2.val = none
        exact byteVal?_none bytes.val i2.val hge2
      simp only [hnot1, hge2, hadd1, hadd2, bind_ok, ite_false, ite_true,
        u8_eq_iff_val, u8_le_iff_val]
      simp only [ForbiddenAt, hb0, hb1none, hb2none]
      by_cases h58 : b.val = 58
      · simp [h58, ForbiddenByte]
      by_cases h9 : b.val = 9
      · simp [h58, h9, ForbiddenByte]
      by_cases h10 : b.val = 10
      · simp [h58, h9, h10, ForbiddenByte]
      by_cases h11 : b.val = 11
      · simp [h58, h9, h10, h11, ForbiddenByte]
      by_cases h12 : b.val = 12
      · simp [h58, h9, h10, h11, h12, ForbiddenByte]
      by_cases h13 : b.val = 13
      · simp [h58, h9, h10, h11, h12, h13, ForbiddenByte]
      by_cases h32 : b.val = 32
      · simp [h58, h9, h10, h11, h12, h13, h32, ForbiddenByte]
      by_cases h194 : b.val = 194
      · simp [h58, h9, h10, h11, h12, h13, h32, h194, ForbiddenByte]
      · simp [h58, h9, h10, h11, h12, h13, h32, h194, ForbiddenByte]

theorem is_forbidden_authority_at_out_of_bounds (bytes : Slice Std.U8) (i : Std.Usize)
    (h : bytes.val.length ≤ i.val) :
    freshness.is_forbidden_authority_at bytes i = .fail .arrayOutOfBounds := by
  have hfail : Slice.index_usize bytes i = .fail .arrayOutOfBounds :=
    Slice.index_usize_eq_fail_iff.mpr ⟨h, rfl⟩
  unfold freshness.is_forbidden_authority_at
  rw [hfail]
  rfl

/-- Exact in-bounds forbidden predicate on arbitrary bytes whenever the
    two-byte lookahead does not overflow a 64-bit `usize`. -/
theorem is_forbidden_authority_at_spec (bytes : Slice Std.U8) (i : Std.Usize)
    (hi : i.val < bytes.val.length)
    (h2 : i.val + 2 < UScalarTy.Usize.size) :
    freshness.is_forbidden_authority_at bytes i =
      .ok (decide (ForbiddenAt bytes.val i.val)) :=
  is_forbidden_authority_at_ok bytes i hi h2

/-- Exact predicate characterization for in-bounds positions. -/
theorem is_forbidden_authority_at_true_iff (bytes : Slice Std.U8) (i : Std.Usize)
    (hi : i.val < bytes.val.length)
    (h2 : i.val + 2 < UScalarTy.Usize.size) :
    freshness.is_forbidden_authority_at bytes i = .ok true ↔
      ForbiddenAt bytes.val i.val := by
  rw [is_forbidden_authority_at_spec bytes i hi h2]
  simp

theorem is_ascii_digit_total_exact (byte : Std.U8) :
    ∃ b, freshness.is_ascii_digit byte = .ok b ∧ (b = true ↔ IsAsciiDigit byte) :=
  ⟨_, is_ascii_digit_exact byte, by simp⟩

-- ---------------------------------------------------------------------------
-- Authority validation loop.

/-- Exact terminal value of the authority loop from an arbitrary cursor. -/
private theorem authority_valid_loop_runs_aux (bytes : Slice Std.U8)
    (hcap : bytes.val.length + 1 < UScalarTy.Usize.size) :
    ∀ (rest : List Std.U8) (i : Std.Usize),
      i.val ≤ bytes.val.length →
      bytes.val.drop i.val = rest →
      ∃ n b, n ≤ rest.length + 1 ∧
        Runs (freshness.authority_valid_loop.body bytes) i n (.ok b) ∧
        (b = true ↔ bytes.val ≠ [] ∧
          ∀ j, i.val ≤ j → j < bytes.val.length → ¬ ForbiddenAt bytes.val j) := by
  intro rest
  induction rest with
  | nil =>
    intro i hi hdrop
    have hlen : i.val = bytes.val.length := by
      have := List.drop_eq_nil_iff.mp hdrop
      omega
    have hnot : ¬ (i < Slice.len bytes) := by
      show ¬ i.val < bytes.val.length; omega
    have hbody : freshness.authority_valid_loop.body bytes i =
        .ok (.done (decide (bytes.val ≠ []))) := by
      unfold freshness.authority_valid_loop.body
      simp only [hnot, ite_false, bind_ok]
      unfold core.slice.Slice.is_empty
      cases hb : bytes.val <;> simp
    refine ⟨1, decide (bytes.val ≠ []), by simp, .done hbody, ?_⟩
    constructor
    · intro h
      by_cases hb : bytes.val = []
      · exact False.elim (by simp [hb] at h)
      · exact ⟨hb, fun j hj hjl => by omega⟩
    · rintro ⟨hne, _⟩
      by_cases hb : bytes.val = []
      · exact (hne hb).elim
      · simp [hb]
  | cons x rest ih =>
    intro i hi hdrop
    have hpos : i.val < bytes.val.length := by
      have hlen := congrArg List.length hdrop
      simp at hlen
      omega
    have hxeq : bytes.val[i.val]'hpos = x := by
      have hhead : bytes.val[i.val]? = some x := by
        rw [← List.head?_drop, hdrop]; rfl
      exact List.getElem?_eq_some_iff.mp hhead |>.2.symm |> fun h => by
        -- h : x = bytes.val[i.val]; use reverse
        exact h.symm
    have hdrop1 : bytes.val.drop (i.val + 1) = rest := by
      have htail := congrArg List.tail hdrop
      rw [List.tail_drop] at htail
      simpa using htail
    have hcond : i < Slice.len bytes := hpos
    have hidx : freshness.is_forbidden_authority_at bytes i =
        .ok (decide (ForbiddenAt bytes.val i.val)) :=
      is_forbidden_authority_at_ok bytes i hpos (by omega)
    by_cases hforb : ForbiddenAt bytes.val i.val
    · have htrue : freshness.is_forbidden_authority_at bytes i = .ok true := by
        rw [hidx]; simp [hforb]
      have hbody : freshness.authority_valid_loop.body bytes i = .ok (.done false) := by
        unfold freshness.authority_valid_loop.body
        simp only [hcond, ite_true, bind_ok, htrue]
      refine ⟨1, false, by simp, .done hbody, ?_⟩
      constructor
      · intro h; cases h
      · rintro ⟨_, hall⟩
        exfalso
        exact (hall i.val (Nat.le_refl _) hpos) hforb
    · have hfalse : freshness.is_forbidden_authority_at bytes i = .ok false := by
        rw [hidx]; simp [hforb]
      have hi1safe : i.val + 1 < UScalarTy.Usize.size := by
        have := bytes.bound; omega
      let i1 : Std.Usize := ⟨i.val + 1, hi1safe⟩
      have hadd : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok i1 := by
        have := UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) (by
          change i.val + 1 < UScalarTy.Usize.size; exact hi1safe)
        simpa [i1] using this
      have hbody : freshness.authority_valid_loop.body bytes i = .ok (.cont i1) := by
        unfold freshness.authority_valid_loop.body
        simp only [hcond, ite_true, bind_ok, hfalse, Bool.false_eq_true, ite_false,
          hadd]
      have hi1le : i1.val ≤ bytes.val.length := by
        change i.val + 1 ≤ bytes.val.length; omega
      have hdrop1' : bytes.val.drop i1.val = rest := by
        change bytes.val.drop (i.val + 1) = rest
        exact hdrop1
      obtain ⟨n, b, hn, run, spec⟩ := ih i1 hi1le hdrop1'
      refine ⟨n + 1, b, ?_, .cont hbody run, ?_⟩
      · simp only [List.length_cons]
        omega
      · constructor
        · intro h
          obtain ⟨hne, hall⟩ := spec.mp h
          refine ⟨hne, ?_⟩
          intro j hj hjl
          by_cases hji : j = i.val
          · subst hji; exact hforb
          · have hj1 : i1.val ≤ j := by
              change i.val + 1 ≤ j
              omega
            exact hall j hj1 hjl
        · rintro ⟨hne, hall⟩
          apply spec.mpr
          refine ⟨hne, ?_⟩
          intro j hj hjl
          have hj' : i.val + 1 ≤ j := hj
          exact hall j (by omega) hjl

theorem authority_valid_exact (bytes : Slice Std.U8)
    (hcap : bytes.val.length + 1 < UScalarTy.Usize.size) (b : Bool) :
    freshness.authority_valid bytes = .ok b ↔
      (b = true ↔ AuthorityValid bytes.val) := by
  obtain ⟨n, b0, hn, run, spec⟩ :=
    authority_valid_loop_runs_aux bytes hcap bytes.val ⟨0, by decide⟩
      (Nat.zero_le _) rfl
  have hsteps : n ≤ LoopBound.steps (⟨0, by decide⟩ : Std.Usize) := by
    simp only [LoopBound.steps]
    have hlen := bytes.bound
    have hn' : n ≤ bytes.val.length + 1 := by simpa using hn
    omega
  have hres : freshness.authority_valid bytes = .ok b0 := by
    unfold freshness.authority_valid freshness.authority_valid_loop
    change iterate (fun i1 => freshness.authority_valid_loop.body bytes i1)
      (LoopBound.steps (⟨0, by decide⟩ : Std.Usize)) (⟨0, by decide⟩ : Std.Usize) = .ok b0
    exact run.iterate_eq hsteps
  have hspec : b0 = true ↔ AuthorityValid bytes.val := by
    constructor
    · intro h
      have := spec.mp h
      refine ⟨this.1, ?_⟩
      intro j hlt
      have h0le : (⟨0, by decide⟩ : Std.Usize).val ≤ j := by
        change 0 ≤ j; exact Nat.zero_le j
      exact this.2 j h0le hlt
    · rintro ⟨hne, hall⟩
      apply spec.mpr
      refine ⟨hne, ?_⟩
      intro j _
      intro hlt
      exact hall j hlt
  rw [hres, Result.ok.injEq]
  cases b <;> cases b0 <;> simp_all

theorem authority_valid_total (bytes : Slice Std.U8)
    (hcap : bytes.val.length + 1 < UScalarTy.Usize.size) :
    ∃ b, freshness.authority_valid bytes = .ok b := by
  by_cases h : AuthorityValid bytes.val
  · exact ⟨true, (authority_valid_exact bytes hcap true).mpr (by simp [h])⟩
  · exact ⟨false, (authority_valid_exact bytes hcap false).mpr (by simp [h])⟩

theorem authority_valid_true_iff (bytes : Slice Std.U8)
    (hcap : bytes.val.length + 1 < UScalarTy.Usize.size) :
    freshness.authority_valid bytes = .ok true ↔ AuthorityValid bytes.val :=
  (authority_valid_exact bytes hcap true).trans (by simp)

theorem authority_valid_false_iff (bytes : Slice Std.U8)
    (hcap : bytes.val.length + 1 < UScalarTy.Usize.size) :
    freshness.authority_valid bytes = .ok false ↔ ¬ AuthorityValid bytes.val :=
  (authority_valid_exact bytes hcap false).trans (by simp)


-- ---------------------------------------------------------------------------
-- Canonical decimal components and decimal byte strings.

def DigitStep (acc : Nat) (b : Std.U8) : Nat := acc * 10 + (b.val - 48)

def DigitValue (xs : List Std.U8) : Nat := xs.foldl DigitStep 0

def CanonicalDecimalBytes (bytes : List Std.U8) : Prop :=
  bytes ≠ [] ∧ bytes.length ≤ 16 ∧
  (∀ b ∈ bytes, IsAsciiDigit b) ∧
  (bytes.length ≤ 1 ∨ byteVal? bytes 0 ≠ some 48) ∧
  DigitValue bytes ≤ 9007199254740991

private theorem digitStep_append_singleton (xs : List Std.U8) (b : Std.U8) :
    DigitValue (xs ++ [b]) = DigitValue xs * 10 + (b.val - 48) := by
  simp [DigitValue, DigitStep, List.foldl_append]

private theorem digitValue_prefix_step (xs : List Std.U8) (b : Std.U8) :
    DigitValue (xs ++ [b]) = DigitStep (DigitValue xs) b :=
  digitStep_append_singleton xs b

private theorem foldl_digits_bound (xs : List Std.U8)
    (h : ∀ b ∈ xs, IsAsciiDigit b) :
    ∀ (init k : Nat), init < 10 ^ k →
      xs.foldl DigitStep init < 10 ^ (k + xs.length) := by
  induction xs with
  | nil =>
    intro init k hk
    simpa using hk
  | cons a xs ih =>
    intro init k hk
    have ha := h a (by simp)
    have htail : ∀ b ∈ xs, IsAsciiDigit b := by
      intro b hb
      exact h b (by simp [hb])
    have hdigit : a.val - 48 ≤ 9 := by
      have := ha.2; omega
    have hpowpos : 0 < 10 ^ k := Nat.pow_pos (by decide : 0 < 10)
    have hk1 : DigitStep init a < 10 ^ (k + 1) := by
      unfold DigitStep
      have hpow : 10 ^ (k + 1) = 10 ^ k * 10 := by
        rw [Nat.pow_succ]
      rw [hpow]
      omega
    have hk' : k + 1 + xs.length = k + (a :: xs).length := by simp; omega
    have := ih htail (DigitStep init a) (k + 1) hk1
    simpa [List.foldl_cons, hk'] using this

private theorem foldl_digits_bound_16 (xs : List Std.U8)
    (hlen : xs.length ≤ 16) (h : ∀ b ∈ xs, IsAsciiDigit b) :
    DigitValue xs < 10 ^ xs.length := by
  have := foldl_digits_bound xs h 0 0 (by decide)
  simpa [DigitValue] using this

private theorem digitValue_lt_u64 (xs : List Std.U8)
    (hlen : xs.length ≤ 16) (h : ∀ b ∈ xs, IsAsciiDigit b) :
    DigitValue xs < UScalarTy.U64.size := by
  have hb := foldl_digits_bound_16 xs hlen h
  have hp : 10 ^ xs.length ≤ 10 ^ 16 := Nat.pow_le_pow_right (by decide) hlen
  have h16 : (10 ^ 16 : Nat) < UScalarTy.U64.size := by decide
  omega

private theorem digitValue_append (xs ys : List Std.U8) :
    (xs ++ ys).foldl DigitStep 0 = ys.foldl DigitStep (xs.foldl DigitStep 0) := by
  rw [List.foldl_append]

private def decComp0Body (bytes : Slice Std.U8) (s : Std.U64 × Std.Usize) :
    Result (ControlFlow (Std.U64 × Std.Usize) (Option Std.U64)) :=
  freshness.decimal_component_loop0.body bytes s.1 s.2

private theorem decimal_component_loop0_runs (bytes : Slice Std.U8)
    (hlen : bytes.val.length ≤ 16) :
    ∀ (pref rest : List Std.U8) (value : Std.U64) (i : Std.Usize),
      (hbytes : bytes.val = pref ++ rest) →
      (hi : i.val = pref.length) →
      (hprefdigits : ∀ b ∈ pref, IsAsciiDigit b) →
      (hval : value.val = DigitValue pref) →
      ∃ n, n ≤ rest.length + 1 ∧
        Runs (decComp0Body bytes) (value, i) n
          (.ok (if h : (∀ b ∈ rest, IsAsciiDigit b) ∧
                       DigitValue (pref ++ rest) ≤ 9007199254740991
                then (some ⟨DigitValue (pref ++ rest), by
                  have hall : ∀ b ∈ pref ++ rest, IsAsciiDigit b := by
                    intro b hb
                    rcases List.mem_append.mp hb with hp | hr
                    · exact hprefdigits b hp
                    · exact h.1 b hr
                  have hlen' : (pref ++ rest).length ≤ 16 := by
                    rw [← hbytes]
                    exact hlen
                  exact digitValue_lt_u64 (pref ++ rest) hlen' hall⟩ : Option Std.U64)
                else none)) := by
  intro pref rest
  induction rest generalizing pref with
  | nil =>
    intro value i hbytes hi hprefdigits hval
    have hirel : i.val = bytes.val.length := by
      rw [hbytes]
      simp [hi]
    have hnot : ¬ (i < Slice.len bytes) := by
      show ¬ i.val < bytes.val.length; omega
    have hmax : freshness.max_safe = .ok (⟨9007199254740991, by decide⟩ : Std.U64) := rfl
    have hsteps : decComp0Body bytes (value, i) =
        .ok (.done (if value > (⟨9007199254740991, by decide⟩ : Std.U64)
                    then none else some value)) := by
      unfold decComp0Body freshness.decimal_component_loop0.body
      simp only [hnot, ite_false, bind_ok, hmax]
      split <;> rfl
    have hprefrest : pref ++ [] = pref := by simp
    have hcond : ((∀ b ∈ ([] : List Std.U8), IsAsciiDigit b) ∧
        DigitValue (pref ++ []) ≤ 9007199254740991) ↔
        ¬ value > (⟨9007199254740991, by decide⟩ : Std.U64) := by
      constructor
      · rintro ⟨_, hle⟩ hgt
        have hgt' : 9007199254740991 < value.val := hgt
        simp only [hprefrest] at hle
        omega
      · intro hngt
        refine ⟨by simp, ?_⟩
        have hle : value.val ≤ 9007199254740991 := by
          have := value.bound
          have hn : ¬ 9007199254740991 < value.val := hngt
          omega
        rw [hprefrest, ← hval]
        exact hle
    have htarget : (if h : (∀ b ∈ ([] : List Std.U8), IsAsciiDigit b) ∧
        DigitValue (pref ++ []) ≤ 9007199254740991
        then (some ⟨DigitValue (pref ++ []), by
          have hall : ∀ b ∈ pref ++ [], IsAsciiDigit b := by
            intro b hb
            rcases List.mem_append.mp hb with hp | hr
            · exact hprefdigits b hp
            · simp at hr
          have hlen' : (pref ++ []).length ≤ 16 := by
            rw [← hbytes]
            exact hlen
          exact digitValue_lt_u64 (pref ++ []) hlen' hall⟩ : Option Std.U64)
        else none) =
        (if value > (⟨9007199254740991, by decide⟩ : Std.U64) then none
         else some value) := by
      by_cases hc : value > (⟨9007199254740991, by decide⟩ : Std.U64)
      · have hcn : ¬ ((∀ b ∈ ([] : List Std.U8), IsAsciiDigit b) ∧
            DigitValue (pref ++ []) ≤ 9007199254740991) := fun h => hcond.mp h hc
        rw [dite_eq_right hcn, ite_eq_left hc]
      · have hct : ((∀ b ∈ ([] : List Std.U8), IsAsciiDigit b) ∧
            DigitValue (pref ++ []) ≤ 9007199254740991) := hcond.mpr hc
        have hsome : (some ⟨DigitValue (pref ++ []), by
          have hall : ∀ b ∈ pref ++ [], IsAsciiDigit b := by
            intro b hb
            rcases List.mem_append.mp hb with hp | hr
            · exact hprefdigits b hp
            · simp at hr
          have hlen' : (pref ++ []).length ≤ 16 := by
            rw [← hbytes]
            exact hlen
          exact digitValue_lt_u64 (pref ++ []) hlen' hall⟩ : Option Std.U64) =
            some value := by
          rw [Option.some.injEq]
          apply UScalar.val_inj
          simpa [hprefrest] using hval.symm
        rw [dite_eq_left hct, ite_eq_right hc, hsome]
    refine ⟨1, by simp, Runs.done ?_⟩
    rw [hsteps, ← htarget]
  | cons x tail ih =>
    intro value i hbytes hi hprefdigits hval
    have hpos : i.val < bytes.val.length := by
      rw [hbytes, hi]
      simp
    have hcond : i < Slice.len bytes := hpos
    have hxhead : bytes.val[i.val]'hpos = x := by
      have hget : bytes.val[i.val]? = some x := by
        rw [hbytes, hi]
        simp [List.getElem?_append_right]
      rw [List.getElem?_eq_getElem hpos] at hget
      exact Option.some.inj hget
    have hidx : Slice.index_usize bytes i = .ok x := by
      simpa [hxhead] using Slice.index_usize_of_lt bytes i hpos
    have hplen : pref.length ≤ 15 := by
      have hl := congrArg List.length hbytes
      simp only [List.length_append, List.length_cons] at hl
      omega
    by_cases hxd : IsAsciiDigit x
    · have hdigit : freshness.is_ascii_digit x = .ok true := by
        rw [is_ascii_digit_exact]; simp [hxd]
      have hprefval : value.val < 10 ^ pref.length := by
        rw [hval]
        exact foldl_digits_bound_16 pref (by omega) hprefdigits
      have hpow : 10 ^ pref.length ≤ 10 ^ 15 :=
        Nat.pow_le_pow_right (by decide) hplen
      have hmulbound : value.val * 10 < UScalarTy.U64.size := by
        have h1 : value.val * 10 < 10 ^ 15 * 10 :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_of_lt_of_le hprefval hpow) (by decide)
        have h2 : (10 : Nat) ^ 15 * 10 = 10 ^ 16 := by
          rw [show (16 : Nat) = 15 + 1 by rfl, Nat.pow_succ]
        have h3 : (10 : Nat) ^ 16 < UScalarTy.U64.size := by decide
        omega
      let p : Std.U64 := ⟨value.val * 10, hmulbound⟩
      have hmul : value * (⟨10, by decide⟩ : Std.U64) = Result.ok p := by
        apply UScalar.mul_of_lt
      have hxle : (⟨48, by decide⟩ : Std.U8).val ≤ x.val := hxd.1
      let sub : Std.U8 := ⟨x.val - 48, by have := x.bound; omega⟩
      have hsub : x - (⟨48, by decide⟩ : Std.U8) = Result.ok sub :=
        UScalar.sub_of_le x _ hxle
      let casted : Std.U64 := UScalar.cast .U64 sub
      have hcast : UScalar.cast .U64 sub = casted := rfl
      have hcastval : casted.val = x.val - 48 := by
        dsimp [casted]
        rw [UScalar.cast_val_of_bits_le sub (by decide : UScalarTy.U8.bits ≤ UScalarTy.U64.bits)]
      have hdigits' : ∀ b ∈ pref ++ [x], IsAsciiDigit b := by
        intro b hb
        rcases List.mem_append.mp hb with hp | hx
        · exact hprefdigits b hp
        · simp at hx; subst hx; exact hxd
      have hlen' : (pref ++ [x]).length ≤ 16 := by
        have hl := congrArg List.length hbytes
        simp only [List.length_append, List.length_cons] at hl
        simp only [List.length_append, List.length_cons, List.length_singleton,
          List.length_nil]
        omega
      have haddbound : p.val + casted.val < UScalarTy.U64.size := by
        have hfinal := digitValue_lt_u64 (pref ++ [x]) hlen' hdigits'
        have hvalstep : DigitValue (pref ++ [x]) = value.val * 10 + (x.val - 48) := by
          rw [digitValue_prefix_step pref x, hval]
          rfl
        rw [hvalstep] at hfinal
        rw [show p.val = value.val * 10 from rfl, hcastval]
        exact hfinal
      let p1 : Std.U64 := ⟨p.val + casted.val, haddbound⟩
      have hadd : p + casted = Result.ok p1 := UScalar.add_of_lt p casted haddbound
      have hi1safe : i.val + 1 < UScalarTy.Usize.size := by
        have := bytes.bound; omega
      let i1 : Std.Usize := ⟨i.val + 1, hi1safe⟩
      have haddI : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok i1 := by
        have := UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) (by
          change i.val + 1 < UScalarTy.Usize.size; exact hi1safe)
        simpa [i1] using this
      have hbody : decComp0Body bytes (value, i) = .ok (.cont (p1, i1)) := by
        unfold decComp0Body freshness.decimal_component_loop0.body
        simp only [hcond, ite_true, bind_ok, hidx, hdigit, hmul, hsub, lift,
          hcast, hadd, haddI]
      have hbytes' : bytes.val = (pref ++ [x]) ++ tail := by
        rw [hbytes]
        simp [List.append_assoc]
      have hi' : i1.val = (pref ++ [x]).length := by
        simp [i1, hi]
      have hval' : p1.val = DigitValue (pref ++ [x]) := by
        have hvalstep : DigitValue (pref ++ [x]) = value.val * 10 + (x.val - 48) := by
          rw [digitValue_prefix_step pref x, hval]
          rfl
        simp only [p1, p]
        rw [hcastval]
        rw [← hvalstep]
      obtain ⟨n, hn, run⟩ := ih (pref ++ [x]) p1 i1 hbytes' hi' hdigits' hval'
      have hiff : ((∀ b ∈ x :: tail, IsAsciiDigit b) ∧
          DigitValue (pref ++ (x :: tail)) ≤ 9007199254740991) ↔
          ((∀ b ∈ tail, IsAsciiDigit b) ∧
          DigitValue ((pref ++ [x]) ++ tail) ≤ 9007199254740991) := by
        simp only [List.mem_cons, forall_eq_or_imp, hxd, true_and]
        simp only [List.append_assoc, List.singleton_append]
      have hR : (if h : (∀ b ∈ x :: tail, IsAsciiDigit b) ∧
          DigitValue (pref ++ (x :: tail)) ≤ 9007199254740991
          then (some ⟨DigitValue (pref ++ (x :: tail)), by
            have hall : ∀ b ∈ pref ++ (x :: tail), IsAsciiDigit b := by
              intro b hb
              rcases List.mem_append.mp hb with hp | hr
              · exact hprefdigits b hp
              · exact h.1 b hr
            have hlen2 : (pref ++ (x :: tail)).length ≤ 16 := by
              rw [← hbytes]; exact hlen
            exact digitValue_lt_u64 _ hlen2 hall⟩ : Option Std.U64)
          else none) =
          (if h : (∀ b ∈ tail, IsAsciiDigit b) ∧
          DigitValue ((pref ++ [x]) ++ tail) ≤ 9007199254740991
          then (some ⟨DigitValue ((pref ++ [x]) ++ tail), by
            have hall : ∀ b ∈ (pref ++ [x]) ++ tail, IsAsciiDigit b := by
              intro b hb
              rcases List.mem_append.mp hb with hp | hr
              · rcases List.mem_append.mp hp with hpp | hx
                · exact hprefdigits b hpp
                · simp at hx; subst hx; exact hxd
              · exact h.1 b hr
            have hlen2 : ((pref ++ [x]) ++ tail).length ≤ 16 := by
              rw [List.append_assoc]
              change (pref ++ (x :: tail)).length ≤ 16
              rw [← hbytes]; exact hlen
            exact digitValue_lt_u64 _ hlen2 hall⟩ : Option Std.U64)
          else none) := by
        by_cases hc : (∀ b ∈ x :: tail, IsAsciiDigit b) ∧
            DigitValue (pref ++ (x :: tail)) ≤ 9007199254740991
        · have hc' := hiff.mp hc
          rw [dite_eq_left hc, dite_eq_left hc']
          congr 1
          apply UScalar.val_inj
          simp only [List.append_assoc, List.singleton_append]
        · have hc' : ¬ ((∀ b ∈ tail, IsAsciiDigit b) ∧
              DigitValue ((pref ++ [x]) ++ tail) ≤ 9007199254740991) :=
            fun h => hc (hiff.mpr h)
          rw [dite_eq_right hc, dite_eq_right hc']
      have run' : Runs (decComp0Body bytes) (value, i) (n + 1)
          (.ok (if h : (∀ b ∈ x :: tail, IsAsciiDigit b) ∧
              DigitValue (pref ++ (x :: tail)) ≤ 9007199254740991
              then (some ⟨DigitValue (pref ++ (x :: tail)), by
                have hall : ∀ b ∈ pref ++ (x :: tail), IsAsciiDigit b := by
                  intro b hb
                  rcases List.mem_append.mp hb with hp | hr
                  · exact hprefdigits b hp
                  · exact h.1 b hr
                have hlen2 : (pref ++ (x :: tail)).length ≤ 16 := by
                  rw [← hbytes]; exact hlen
                exact digitValue_lt_u64 _ hlen2 hall⟩ : Option Std.U64)
              else none)) := by
        refine Runs.cont hbody ?_
        rw [hR]
        exact run
      refine ⟨n + 1, ?_, run'⟩
      simp only [List.length_cons]
      omega
    · have hnon : freshness.is_ascii_digit x = .ok false := by
        rw [is_ascii_digit_exact]; simp [hxd]
      have hbody : decComp0Body bytes (value, i) = .ok (.done none) := by
        unfold decComp0Body freshness.decimal_component_loop0.body
        simp only [hcond, ite_true, bind_ok, hidx, hnon, Bool.false_eq_true, ite_false]
      refine ⟨1, by simp, Runs.done ?_⟩
      have hnotall : ¬ (∀ b ∈ x :: tail, IsAsciiDigit b) := by
        intro hall; exact hxd (hall x (by simp))
      have hif : (if h : (∀ b ∈ x :: tail, IsAsciiDigit b) ∧
          DigitValue (pref ++ (x :: tail)) ≤ 9007199254740991
          then (some ⟨DigitValue (pref ++ (x :: tail)), by
            have hall : ∀ b ∈ pref ++ (x :: tail), IsAsciiDigit b := by
              intro b hb
              rcases List.mem_append.mp hb with hp | hr
              · exact hprefdigits b hp
              · exact h.1 b hr
            have hlen2 : (pref ++ (x :: tail)).length ≤ 16 := by
              rw [← hbytes]; exact hlen
            exact digitValue_lt_u64 _ hlen2 hall⟩ : Option Std.U64)
          else none) = none := by
        rw [dite_eq_right (fun h => hnotall h.1)]
      rw [hbody, hif]

private theorem slice_is_empty_exact {α : Type} (xs : Slice α) :
    core.slice.Slice.is_empty xs = .ok (decide (xs.val = [])) := by
  unfold core.slice.Slice.is_empty
  cases xs.val <;> rfl

private theorem decimal_component_loop1_body_eq :
    freshness.decimal_component_loop1.body = freshness.decimal_component_loop0.body := rfl

private theorem decimal_component_loop1_eq (bytes : Slice Std.U8)
    (value : Std.U64) (i : Std.Usize) :
    freshness.decimal_component_loop1 bytes value i =
      freshness.decimal_component_loop0 bytes value i := by
  unfold freshness.decimal_component_loop1 freshness.decimal_component_loop0
  rw [decimal_component_loop1_body_eq]

private theorem decimal_loop_exact (bytes : Slice Std.U8)
    (hlen : bytes.val.length ≤ 16) :
    ∃ o : Option Std.U64,
      freshness.decimal_component_loop0 bytes (⟨0, by decide⟩ : Std.U64)
        (⟨0, by decide⟩ : Std.Usize) = .ok o ∧
      ((o = none ∧ ¬ ((∀ b ∈ bytes.val, IsAsciiDigit b) ∧
          DigitValue bytes.val ≤ 9007199254740991)) ∨
       (∃ v, o = some v ∧ v.val = DigitValue bytes.val ∧
          (∀ b ∈ bytes.val, IsAsciiDigit b) ∧
          DigitValue bytes.val ≤ 9007199254740991)) := by
  let u0 : Std.U64 := ⟨0, by decide⟩
  let i0 : Std.Usize := ⟨0, by decide⟩
  have hD0 : DigitValue ([] : List Std.U8) = 0 := rfl
  obtain ⟨n, hn, run⟩ := decimal_component_loop0_runs bytes hlen [] bytes.val u0 i0
    (by simp) rfl (by simp) hD0
  have hiter : freshness.decimal_component_loop0 bytes u0 i0 =
      iterate (decComp0Body bytes) (LoopBound.steps (u0, i0)) (u0, i0) := by
    unfold freshness.decimal_component_loop0
    change Aeneas.Bounded.loop (fun (value, i) =>
        freshness.decimal_component_loop0.body bytes value i) (u0, i0) = _
    unfold Aeneas.Bounded.loop
    rfl
  have hsteps : n ≤ LoopBound.steps (u0, i0) := by
    simp only [LoopBound.steps]
    change n ≤ UScalarTy.Usize.size - 0
    have hn' : n ≤ bytes.val.length + 1 := by simpa using hn
    have := bytes.bound
    omega
  have hres := run.iterate_eq hsteps
  rw [← hiter] at hres
  by_cases hcond : (∀ b ∈ bytes.val, IsAsciiDigit b) ∧
      DigitValue bytes.val ≤ 9007199254740991
  · have hif : (if h : (∀ b ∈ bytes.val, IsAsciiDigit b) ∧
        DigitValue ([] ++ bytes.val) ≤ 9007199254740991
        then (some ⟨DigitValue ([] ++ bytes.val), by
          have hall : ∀ b ∈ ([] : List Std.U8) ++ bytes.val, IsAsciiDigit b := by
            intro b hb; simpa using h.1 b (by simpa using hb)
          have hlen' : (([] : List Std.U8) ++ bytes.val).length ≤ 16 := by
            simpa using hlen
          exact digitValue_lt_u64 _ hlen' hall⟩ : Option Std.U64)
        else none) = some ⟨DigitValue bytes.val,
          digitValue_lt_u64 bytes.val hlen hcond.1⟩ := by
      rw [dite_eq_left (by simpa using hcond)]
      congr 1
    rw [hif] at hres
    refine ⟨some ⟨DigitValue bytes.val, digitValue_lt_u64 bytes.val hlen hcond.1⟩,
      by simpa [u0, i0] using hres, .inr ⟨_, rfl, rfl, hcond.1, hcond.2⟩⟩
  · have hif : (if h : (∀ b ∈ bytes.val, IsAsciiDigit b) ∧
        DigitValue ([] ++ bytes.val) ≤ 9007199254740991
        then (some ⟨DigitValue ([] ++ bytes.val), by
          have hall : ∀ b ∈ ([] : List Std.U8) ++ bytes.val, IsAsciiDigit b := by
            intro b hb; simpa using h.1 b (by simpa using hb)
          have hlen' : (([] : List Std.U8) ++ bytes.val).length ≤ 16 := by
            simpa using hlen
          exact digitValue_lt_u64 _ hlen' hall⟩ : Option Std.U64)
        else none) = none := by
      rw [dite_eq_right (by simpa using hcond)]
    rw [hif] at hres
    refine ⟨none, hres, .inl ⟨rfl, by simpa using hcond⟩⟩

private theorem decimal_loop0_if (bytes : Slice Std.U8)
    (hlen : bytes.val.length ≤ 16) :
    freshness.decimal_component_loop0 bytes (⟨0, by decide⟩ : Std.U64)
      (⟨0, by decide⟩ : Std.Usize) =
    .ok (if h : (∀ b ∈ bytes.val, IsAsciiDigit b) ∧
             DigitValue bytes.val ≤ 9007199254740991
         then (some ⟨DigitValue bytes.val, by
           have hall : ∀ b ∈ bytes.val, IsAsciiDigit b := by simpa using h.1
           exact digitValue_lt_u64 bytes.val hlen hall⟩ : Option Std.U64)
         else none) := by
  obtain ⟨o, heq, hcase⟩ := decimal_loop_exact bytes hlen
  by_cases hcond : (∀ b ∈ bytes.val, IsAsciiDigit b) ∧
      DigitValue bytes.val ≤ 9007199254740991
  · rcases hcase with ⟨_, hnc⟩ | ⟨v, hv, hvval, _, _⟩
    · exact False.elim (hnc hcond)
    · rw [heq, hv, dite_eq_left (by simpa using hcond)]
      rw [Result.ok.injEq, Option.some.injEq]
      exact UScalar.val_inj hvval
  · rcases hcase with ⟨hnone, _⟩ | ⟨v, hv, _, hall, hmax⟩
    · rw [heq, hnone, dite_eq_right (by simpa using hcond)]
    · exact False.elim (hcond ⟨hall, hmax⟩)

theorem decimal_component_canonical (bytes : Slice Std.U8) :
    (CanonicalDecimalBytes bytes.val →
      ∃ v : Std.U64, freshness.decimal_component bytes = .ok (some v) ∧
        v.val = DigitValue bytes.val) ∧
    (¬ CanonicalDecimalBytes bytes.val →
      freshness.decimal_component bytes = .ok none) := by
  constructor
  · intro hcan
    obtain ⟨hne, hlen, hdigits, hlead, hmax⟩ := hcan
    have hem : core.slice.Slice.is_empty bytes = .ok false := by
      rw [slice_is_empty_exact]; simp [hne]
    have hnotgt16 : ¬ (Slice.len bytes > (⟨16, by decide⟩ : Std.Usize)) := by
      show ¬ bytes.val.length > 16; omega
    have hloop0 := decimal_loop0_if bytes hlen
    have hloop1 := decimal_component_loop1_eq bytes (⟨0, by decide⟩ : Std.U64)
      (⟨0, by decide⟩ : Std.Usize)
    have hcond : (∀ b ∈ bytes.val, IsAsciiDigit b) ∧
        DigitValue bytes.val ≤ 9007199254740991 := ⟨hdigits, hmax⟩
    unfold freshness.decimal_component
    rw [hem]
    simp only [bind_ok, Bool.false_eq_true, ite_false]
    rw [ite_eq_right hnotgt16]
    by_cases hmore : Slice.len bytes > (⟨1, by decide⟩ : Std.Usize)
    · have hmoreNat : 1 < bytes.val.length := by
        show 1 < bytes.val.length; exact hmore
      have hidx0 : Slice.index_usize bytes (⟨0, by decide⟩ : Std.Usize) =
          .ok (bytes.val[0]'(by omega)) :=
        Slice.index_usize_of_lt bytes _ (by show 0 < bytes.val.length; omega)
      have hfirst : bytes.val[0]'(by omega) ≠ (⟨48, by decide⟩ : Std.U8) := by
        intro h0
        have hbyte0 : byteVal? bytes.val 0 = some 48 := by
          unfold byteVal?
          rw [List.getElem?_eq_getElem (by show 0 < bytes.val.length; omega)]
          exact congrArg (fun x : Std.U8 => some x.val) h0
        rcases hlead with hle | hne0
        · omega
        · exact hne0 hbyte0
      simp only [hmore, ite_true, bind_ok, hidx0]
      rw [ite_eq_right hfirst]
      rw [hloop0, dite_eq_left (by simpa using hcond)]
      exact ⟨_, rfl, rfl⟩
    · have hle1 : bytes.val.length ≤ 1 := by
        have hnm : ¬ (bytes.val.length > 1) := hmore
        omega
      rw [ite_eq_right hmore]
      rw [hloop1, hloop0, dite_eq_left (by simpa using hcond)]
      exact ⟨_, rfl, rfl⟩
  · intro hnotcan
    have hem : core.slice.Slice.is_empty bytes = .ok (decide (bytes.val = [])) :=
      slice_is_empty_exact bytes
    unfold freshness.decimal_component
    rw [hem]
    by_cases hne : bytes.val = []
    · have hdec : decide (bytes.val = []) = true := decide_eq_true hne
      rw [hdec]
      rfl
    · have hdecf : decide (bytes.val = []) = false := decide_eq_false hne
      rw [hdecf]
      simp only [bind_ok, Bool.false_eq_true, ite_false]
      by_cases hgt16 : Slice.len bytes > (⟨16, by decide⟩ : Std.Usize)
      · simp only [hgt16, ite_true]
      · simp only [hgt16, ite_false]
        have hlen : bytes.val.length ≤ 16 := by
          have hnm : ¬ (bytes.val.length > 16) := hgt16
          omega
        have hloop0 := decimal_loop0_if bytes hlen
        have hloop1 := decimal_component_loop1_eq bytes (⟨0, by decide⟩ : Std.U64)
          (⟨0, by decide⟩ : Std.Usize)
        by_cases hmore : Slice.len bytes > (⟨1, by decide⟩ : Std.Usize)
        · have hmoreNat : 1 < bytes.val.length := by
            show 1 < bytes.val.length; exact hmore
          have hidx0 : Slice.index_usize bytes (⟨0, by decide⟩ : Std.Usize) =
              .ok (bytes.val[0]'(by show 0 < bytes.val.length; omega)) :=
            Slice.index_usize_of_lt bytes _ (by show 0 < bytes.val.length; omega)
          simp only [hmore, ite_true, bind_ok, hidx0]
          by_cases hzero : bytes.val[0]'(by show 0 < bytes.val.length; omega) = (⟨48, by decide⟩ : Std.U8)
          · rw [ite_eq_left hzero]
          · rw [ite_eq_right hzero]
            rw [hloop0]
            have hnotcond : ¬ ((∀ b ∈ bytes.val, IsAsciiDigit b) ∧
                DigitValue bytes.val ≤ 9007199254740991) := by
              intro hc
              apply hnotcan
              refine ⟨hne, hlen, hc.1, Or.inr ?_, hc.2⟩
              intro hbyte
              have hval0 : bytes.val[0]'(by show 0 < bytes.val.length; omega) =
                  (⟨48, by decide⟩ : Std.U8) := by
                unfold byteVal? at hbyte
                rw [List.getElem?_eq_getElem (by show 0 < bytes.val.length; omega)] at hbyte
                exact UScalar.val_inj (Option.some.inj hbyte)
              exact hzero hval0
            rw [dite_eq_right hnotcond]
        · rw [ite_eq_right hmore]
          rw [hloop1, hloop0]
          have hnotcond : ¬ ((∀ b ∈ bytes.val, IsAsciiDigit b) ∧
              DigitValue bytes.val ≤ 9007199254740991) := by
            intro hc
            apply hnotcan
            have hle1 : bytes.val.length ≤ 1 := by
              have hnm : ¬ (bytes.val.length > 1) := hmore
              omega
            exact ⟨hne, hlen, hc.1, Or.inl hle1, hc.2⟩
          rw [dite_eq_right hnotcond]


-- ---------------------------------------------------------------------------
-- Decimal byte-string codec.

theorem digitByteFromMod_bound (v : Nat) :
    48 + v % 10 < UScalarTy.U8.size := by
  have := Nat.mod_lt v (by decide : 0 < 10)
  change 48 + v % 10 < 256
  omega

def digitByteFromMod (v : Nat) : Std.U8 :=
  ⟨48 + v % 10, digitByteFromMod_bound v⟩

def DecDigits (v : Nat) : List Std.U8 :=
  if hv : v = 0 then []
  else DecDigits (v / 10) ++ [digitByteFromMod v]
termination_by v
decreasing_by
  have hvpos : 0 < v := by omega
  exact Nat.div_lt_self hvpos (by decide : 1 < 10)

def DecimalBytesSpec (v : Nat) : List Std.U8 :=
  if v = 0 then [⟨48, by decide⟩] else DecDigits v

private theorem decDigits_zero : DecDigits 0 = [] := by
  rw [DecDigits]; simp

private theorem decDigits_pos {v : Nat} (hv : v ≠ 0) :
    DecDigits v = DecDigits (v / 10) ++ [digitByteFromMod v] := by
  rw [DecDigits]
  simp [hv]

private theorem decimalBytesSpec_pos {v : Nat} (hv : v ≠ 0) :
    DecimalBytesSpec v = DecDigits v := by
  unfold DecimalBytesSpec
  simp [hv]

private theorem decimalBytesSpec_zero : DecimalBytesSpec 0 = [⟨48, by decide⟩] := by
  unfold DecimalBytesSpec; simp

private theorem decDigits_length_le (v : Nat) : ∀ k : Nat, v < 10 ^ k →
    (DecDigits v).length ≤ k := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    intro k hk
    cases k with
    | zero =>
      simp only [Nat.pow_zero] at hk
      have : v = 0 := by omega
      rw [this, decDigits_zero]; simp
    | succ k =>
      by_cases hv : v = 0
      · rw [hv, decDigits_zero]; simp
      · rw [decDigits_pos hv]
        have hpow : (10 : Nat) ^ (k + 1) = 10 ^ k * 10 := Nat.pow_succ 10 k
        rw [hpow] at hk
        have hdiv : v / 10 < 10 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hk)
        have hlt : v / 10 < v := Nat.div_lt_self (by omega) (by decide)
        have hrec := ih (v / 10) hlt k hdiv
        simp only [List.length_append, List.length_singleton]
        omega

private theorem decDigits_length_le20 (v : Std.U64) :
    (DecDigits v.val).length ≤ 20 := by
  have hsize : UScalarTy.U64.size < (10 : Nat) ^ 20 := by decide
  have hb : v.val < 10 ^ 20 := by
    have := v.bound
    omega
  exact decDigits_length_le v.val 20 hb

private theorem decDigits_length_pos_step {v : Nat} (hv : v ≠ 0) :
    (DecDigits v).length = (DecDigits (v / 10)).length + 1 := by
  rw [decDigits_pos hv]
  simp

private theorem decimalBytesSpec_length (v : Std.U64) :
    (DecimalBytesSpec v.val).length ≤ 20 := by
  by_cases hv : v.val = 0
  · rw [hv, decimalBytesSpec_zero]; simp
  · rw [decimalBytesSpec_pos hv]
    exact decDigits_length_le20 v

private theorem decDigits_pos' {v : Nat} (hv : v ≠ 0) :
    DecDigits v = DecDigits (v / 10) ++ [digitByteFromMod v] := by
  rw [decDigits_pos hv]

private def decBytesLoop0Body (s : Std.U64 × (alloc.vec.Vec Std.U8 × Std.Usize)) :
    Result (ControlFlow (Std.U64 × (alloc.vec.Vec Std.U8 × Std.Usize)) (alloc.vec.Vec Std.U8)) :=
  freshness.decimal_bytes_loop0.body s.1 s.2.1 s.2.2

private def decBytesLoop1Body (digits : alloc.vec.Vec Std.U8)
    (s : alloc.vec.Vec Std.U8 × Std.Usize) :
    Result (ControlFlow (alloc.vec.Vec Std.U8 × Std.Usize)
      (alloc.vec.Vec Std.U8)) :=
  freshness.decimal_bytes_loop1.body digits s.1 s.2

private theorem decimal_bytes_loop0_runs_nat (n : Nat) (hn : n < UScalarTy.U64.size) :
    ∀ (digits : alloc.vec.Vec Std.U8) (steps : Std.Usize) (pref : List Std.U8),
      digits.val = pref →
      steps.val + (DecDigits n).length < 24 →
      pref.length + (DecDigits n).length < UScalarTy.Usize.size →
      ∃ (out : alloc.vec.Vec Std.U8) (m : Nat),
        m ≤ (DecDigits n).length + 1 ∧
        Runs decBytesLoop0Body ((⟨n, hn⟩ : Std.U64), (digits, steps)) m (.ok out) ∧
        out.val = pref ++ (DecDigits n).reverse := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro digits steps pref hdigits hsteps hcap
    by_cases hn0 : n = 0
    · subst hn0
      have hgt : ¬ ((⟨0, hn⟩ : Std.U64) > (⟨0, by decide⟩ : Std.U64)) := by
        show ¬ (0 < 0); decide
      have hbody : decBytesLoop0Body ((⟨0, hn⟩ : Std.U64), (digits, steps)) =
          .ok (.done digits) := by
        unfold decBytesLoop0Body freshness.decimal_bytes_loop0.body
        simp only [hgt, ite_false, bind_ok]
      exact ⟨digits, 1, by simp [decDigits_zero], Runs.done hbody, by simp [decDigits_zero, hdigits]⟩
    · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
      have hvaluegt : (⟨n, hn⟩ : Std.U64) > (⟨0, by decide⟩ : Std.U64) := by
        show 0 < n; exact hnpos
      have hstep24 : steps.val < 24 := by
        have := decDigits_length_pos_step hn0
        omega
      have hcond24 : steps < (⟨24, by decide⟩ : Std.Usize) := hstep24
      have hmod_val : n % 10 < UScalarTy.U8.size := by
        have := Nat.mod_lt n (by decide : 0 < 10)
        change n % 10 < 256; omega
      have hU8size : (10 : Nat) < UScalarTy.U8.size := by decide
      let dval : Std.U64 := ⟨n % 10, by
        have := Nat.mod_lt n (by decide : 0 < 10)
        have hsz : UScalarTy.U64.size = 18446744073709551616 := rfl
        omega⟩
      have hmod : (⟨n, hn⟩ : Std.U64) % (⟨10, by decide⟩ : Std.U64) = Result.ok dval := by
        have := UScalar.mod_of_ne_zero (⟨n, hn⟩ : Std.U64) (⟨10, by decide⟩ : Std.U64) (by decide)
        simpa [dval] using this
      have hdval : dval.val = n % 10 := rfl
      let dcast : Std.U8 := UScalar.cast .U8 dval
      have hcast_eq : UScalar.cast .U8 dval = dcast := rfl
      have hcastval : dcast.val = n % 10 := by
        dsimp [dcast]
        apply UScalar.cast_val_of_lt
        rw [hdval]
        exact hmod_val
      let db : Std.U8 := ⟨48 + n % 10, digitByteFromMod_bound n⟩
      have hdb_eq : (⟨48, by decide⟩ : Std.U8) + dcast = Result.ok db := by
        have hadd_bound : (⟨48, by decide⟩ : Std.U8).val + dcast.val < UScalarTy.U8.size := by
          change 48 + dcast.val < UScalarTy.U8.size
          rw [hcastval]
          exact digitByteFromMod_bound n
        have hadd := UScalar.add_of_lt (⟨48, by decide⟩ : Std.U8) dcast hadd_bound
        simpa [db, hcastval] using hadd
      have hdbval : db.val = 48 + n % 10 := rfl
      have hlenstep0 : (DecDigits n).length = (DecDigits (n / 10)).length + 1 :=
        decDigits_length_pos_step hn0
      have hpush_cap : digits.val.length + 1 < UScalarTy.Usize.size := by
        have := digits.bound
        have hdl : digits.val.length = pref.length := by rw [hdigits]
        have hposlen : 0 < (DecDigits n).length := by omega
        omega
      let digits1 : alloc.vec.Vec Std.U8 :=
        ⟨digits.val ++ [db], by
          have := hpush_cap
          simpa using this⟩
      have hpush : alloc.vec.Vec.push digits db = Result.ok digits1 :=
        alloc.vec.Vec.push_eq_ok_iff.mpr rfl
      have hdivres : (⟨n, hn⟩ : Std.U64) / (⟨10, by decide⟩ : Std.U64) =
          Result.ok (⟨n / 10, by
            have hlt : n / 10 < n := Nat.div_lt_self hnpos (by decide)
            omega⟩ : Std.U64) := by
        have := UScalar.div_of_ne_zero (⟨n, hn⟩ : Std.U64) (⟨10, by decide⟩ : Std.U64) (by decide)
        simpa using this
      let n1 := n / 10
      have hn1 : n1 < UScalarTy.U64.size := Nat.lt_of_le_of_lt (Nat.div_le_self n 10) hn
      let value1 : Std.U64 := ⟨n1, hn1⟩
      have hdivres' : (⟨n, hn⟩ : Std.U64) / (⟨10, by decide⟩ : Std.U64) = Result.ok value1 := by
        simpa [value1, n1] using hdivres
      have hstepssafe : steps.val + 1 < UScalarTy.Usize.size := by
        have h24size : (24 : Nat) < UScalarTy.Usize.size := by decide
        have hst : steps.val < 24 := hstep24
        omega
      let steps1 : Std.Usize := ⟨steps.val + 1, hstepssafe⟩
      have haddsteps : steps + (⟨1, by decide⟩ : Std.Usize) = Result.ok steps1 := by
        have := UScalar.add_of_lt steps (⟨1, by decide⟩ : Std.Usize) (by
          change steps.val + 1 < UScalarTy.Usize.size; exact hstepssafe)
        simpa [steps1] using this
      have hbody : decBytesLoop0Body ((⟨n, hn⟩ : Std.U64), (digits, steps)) =
          .ok (.cont (value1, (digits1, steps1))) := by
        unfold decBytesLoop0Body freshness.decimal_bytes_loop0.body
        simp only [hvaluegt, ite_true, hcond24, bind_ok, hmod, lift, hcast_eq,
          hdb_eq, hpush, hdivres', haddsteps]
      have hdigits1 : digits1.val = pref ++ [digitByteFromMod n] := by
        simp [digits1, hdigits, db, digitByteFromMod, hdbval]
      have hlenstep : (DecDigits n).length = (DecDigits n1).length + 1 := by
        have := decDigits_length_pos_step hn0
        simpa [n1] using this
      have hsteps1 : steps1.val + (DecDigits n1).length < 24 := by
        simp only [steps1]
        omega
      have hcap1 : (pref ++ [digitByteFromMod n]).length +
          (DecDigits n1).length < UScalarTy.Usize.size := by
        have hlenpref : (pref ++ [digitByteFromMod n]).length = pref.length + 1 := by simp
        omega
      have hn1lt : n1 < n := Nat.div_lt_self hnpos (by decide)
      obtain ⟨out, m, hm, run, hout⟩ :=
        ih n1 hn1lt hn1 digits1 steps1 (pref ++ [digitByteFromMod n]) hdigits1 hsteps1 hcap1
      refine ⟨out, m + 1, ?_, Runs.cont hbody run, ?_⟩
      · omega
      · rw [hout]
        have hrev : (DecDigits n).reverse =
            digitByteFromMod n :: (DecDigits n1).reverse := by
          rw [decDigits_pos' hn0]
          have hn1' : n / 10 = n1 := rfl
          rw [hn1']
          simp [List.reverse_append]
        rw [hrev]
        simp [List.append_assoc]

private theorem decimal_bytes_loop0_runs (value : Std.U64) :
    ∀ (digits : alloc.vec.Vec Std.U8) (steps : Std.Usize) (pref : List Std.U8),
      digits.val = pref →
      steps.val + (DecDigits value.val).length < 24 →
      pref.length + (DecDigits value.val).length < UScalarTy.Usize.size →
      ∃ (out : alloc.vec.Vec Std.U8) (m : Nat),
        m ≤ (DecDigits value.val).length + 1 ∧
        Runs decBytesLoop0Body (value, (digits, steps)) m (.ok out) ∧
        out.val = pref ++ (DecDigits value.val).reverse := by
  cases value with
  | mk n hn =>
    exact decimal_bytes_loop0_runs_nat n hn


private theorem decimal_bytes_loop1_runs_aux (digits : alloc.vec.Vec Std.U8) :
    ∀ (k : Nat), ∀ (out : alloc.vec.Vec Std.U8) (i : Std.Usize),
      i.val = k → i.val ≤ digits.val.length →
      out.val.length + i.val < UScalarTy.Usize.size →
      ∃ (out' : alloc.vec.Vec Std.U8) (m : Nat),
        m = i.val + 1 ∧ Runs (decBytesLoop1Body digits) (out, i) m (.ok out') ∧
        out'.val = out.val ++ (digits.val.take i.val).reverse := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro out i hik hi hcap
    by_cases hk0 : k = 0
    · have hi0 : i.val = 0 := by omega
      have hnot : ¬ (i > (⟨0, by decide⟩ : Std.Usize)) := by
        show ¬ (i.val > 0); omega
      have hbody : decBytesLoop1Body digits (out, i) = .ok (.done out) := by
        unfold decBytesLoop1Body freshness.decimal_bytes_loop1.body
        simp only [hnot, ite_false, bind_ok]
      refine ⟨out, 1, by omega, Runs.done hbody, ?_⟩
      rw [hi0]
      simp
    · have hpos : 0 < i.val := by omega
      have hgt : i > (⟨0, by decide⟩ : Std.Usize) := by
        show i.val > 0; exact hpos
      have hle1 : (1 : Nat) ≤ i.val := hpos
      let i1 : Std.Usize := ⟨i.val - 1, by
        have := i.bound
        omega⟩
      have hsub : i - (⟨1, by decide⟩ : Std.Usize) = Result.ok i1 := by
        have := UScalar.sub_of_le i (⟨1, by decide⟩ : Std.Usize) (by
          show 1 ≤ i.val; exact hle1)
        simpa [i1] using this
      have hi1lt : i1.val < digits.val.length := by
        change i.val - 1 < digits.val.length
        omega
      have hidx : Slice.index_usize digits i1 =
          .ok (digits.val[i1.val]'hi1lt) :=
        Slice.index_usize_of_lt digits i1 hi1lt
      have hpushcap : out.val.length + 1 < UScalarTy.Usize.size := by
        have : out.val.length + (i1.val + 1) < UScalarTy.Usize.size := by
          have hi1eq : i1.val + 1 = i.val := by
            change i.val - 1 + 1 = i.val
            omega
          rw [hi1eq]; exact hcap
        omega
      let out1 : alloc.vec.Vec Std.U8 :=
        ⟨out.val ++ [digits.val[i1.val]'hi1lt], by
          have := hpushcap
          simpa using this⟩
      have hpush : alloc.vec.Vec.push out (digits.val[i1.val]'hi1lt) = Result.ok out1 :=
        alloc.vec.Vec.push_eq_ok_iff.mpr rfl
      have hbody : decBytesLoop1Body digits (out, i) = .ok (.cont (out1, i1)) := by
        unfold decBytesLoop1Body freshness.decimal_bytes_loop1.body
        simp only [hgt, ite_true, hsub, bind_ok, alloc.vec.Vec.index_usize_eq,
          alloc.vec.Vec.deref_eq, hidx, hpush]
      have hi1le : i1.val ≤ digits.val.length := Nat.le_of_lt hi1lt
      have hcap1 : out1.val.length + i1.val < UScalarTy.Usize.size := by
        have hi1eq : i1.val + 1 = i.val := by
          change i.val - 1 + 1 = i.val; omega
        have hlen : out1.val.length = out.val.length + 1 := by simp [out1]
        omega
      have hk1 : i1.val = k - 1 := by
        change i.val - 1 = k - 1; omega
      have hk1lt : k - 1 < k := by omega
      obtain ⟨out', m, hm, run, hout⟩ :=
        ih (k - 1) hk1lt out1 i1 hk1 hi1le hcap1
      refine ⟨out', m + 1, by omega, Runs.cont hbody run, ?_⟩
      rw [hout]
      have hik' : i.val = i1.val + 1 := by
        change i.val = i.val - 1 + 1; omega
      have htake : digits.val.take i.val =
          digits.val.take i1.val ++ [digits.val[i1.val]'hi1lt] := by
        rw [hik']
        exact List.take_succ_eq_append_getElem hi1lt
      rw [htake]
      simp only [out1, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.append_assoc]

theorem decimal_bytes_exact (value : Std.U64) :
    ∃ out : alloc.vec.Vec Std.U8,
      freshness.decimal_bytes value = .ok out ∧
      out.val = DecimalBytesSpec value.val := by
  by_cases hv0 : value.val = 0
  · have hveq : value = (⟨0, by decide⟩ : Std.U64) := UScalar.val_inj hv0
    refine ⟨⟨[⟨48, by decide⟩], by decide⟩, ?_, ?_⟩
    · unfold freshness.decimal_bytes
      rw [hveq]
      rfl
    · rw [hv0, decimalBytesSpec_zero]
  · have hvne : value ≠ (⟨0, by decide⟩ : Std.U64) := by
      intro h; apply hv0; exact congrArg UScalar.val h
    have hlen20 := decDigits_length_le20 value
    have hspec : DecimalBytesSpec value.val = DecDigits value.val :=
      decimalBytesSpec_pos hv0
    let d0 : alloc.vec.Vec Std.U8 := alloc.vec.Vec.new Std.U8
    let s0 : Std.Usize := ⟨0, by decide⟩
    have hsteps0 : s0.val + (DecDigits value.val).length < 24 := by
      show 0 + (DecDigits value.val).length < 24; omega
    have hcap0 : ([] : List Std.U8).length + (DecDigits value.val).length <
        UScalarTy.Usize.size := by
      have hsz : UScalarTy.Usize.size = 18446744073709551616 := rfl
      change (0 : Nat) + (DecDigits value.val).length < UScalarTy.Usize.size
      omega
    obtain ⟨digits, m, hm, run0, hdigits⟩ :=
      decimal_bytes_loop0_runs value d0 s0 [] rfl hsteps0 hcap0
    have hd0 : d0.val = [] := rfl
    have hiter0 : freshness.decimal_bytes_loop0 value d0 s0 =
        iterate decBytesLoop0Body (LoopBound.steps (value, (d0, s0)))
          (value, (d0, s0)) := by
      unfold freshness.decimal_bytes_loop0
      change Aeneas.Bounded.loop
        (fun (value1, digits1, steps1) =>
          freshness.decimal_bytes_loop0.body value1 digits1 steps1)
        (value, (d0, s0)) = _
      unfold Aeneas.Bounded.loop
      rfl
    have hstepsBound0 : m ≤ LoopBound.steps (value, (d0, s0)) := by
      simp only [LoopBound.steps]
      change m ≤ UScalarTy.Usize.size - s0.val
      have hsz : UScalarTy.Usize.size = 18446744073709551616 := rfl
      show m ≤ UScalarTy.Usize.size - 0
      omega
    have hres0 : freshness.decimal_bytes_loop0 value d0 s0 = .ok digits := by
      rw [hiter0]
      exact run0.iterate_eq hstepsBound0
    have hdigitsval : digits.val = (DecDigits value.val).reverse := by
      simpa [hd0] using hdigits
    have hdigitslen : digits.val.length ≤ 20 := by
      rw [hdigitsval, List.length_reverse]
      exact hlen20
    let o0 : alloc.vec.Vec Std.U8 := alloc.vec.Vec.new Std.U8
    let i0 : Std.Usize := ⟨digits.val.length, digits.bound⟩
    have hcap1 : o0.val.length + i0.val < UScalarTy.Usize.size := by
      have hsz : UScalarTy.Usize.size = 18446744073709551616 := rfl
      change 0 + digits.val.length < UScalarTy.Usize.size
      omega
    obtain ⟨out, n1, hn1, run1, hout⟩ :=
      decimal_bytes_loop1_runs_aux digits digits.val.length o0 i0 rfl
        (by show i0.val ≤ digits.val.length; exact Nat.le_refl _) hcap1
    have hiter1 : freshness.decimal_bytes_loop1 digits o0 i0 =
        iterate (decBytesLoop1Body digits) (LoopBound.steps (o0, i0)) (o0, i0) := by
      unfold freshness.decimal_bytes_loop1
      change Aeneas.Bounded.loop
        (fun (out1, i1) => freshness.decimal_bytes_loop1.body digits out1 i1)
        (o0, i0) = _
      unfold Aeneas.Bounded.loop
      rfl
    have hstepsBound1 : n1 ≤ LoopBound.steps (o0, i0) := by
      have hn1' : n1 = digits.val.length + 1 := by simpa [i0] using hn1
      have hi0val : i0.val = digits.val.length := rfl
      simp only [LoopBound.steps]
      change n1 ≤ UScalarTy.Usize.size - i0.val
      rw [hn1', hi0val]
      change digits.val.length + 1 ≤ 18446744073709551616 - digits.val.length
      omega
    have hres1 : freshness.decimal_bytes_loop1 digits o0 i0 = .ok out := by
      rw [hiter1]
      exact run1.iterate_eq hstepsBound1
    refine ⟨out, ?_, ?_⟩
    · unfold freshness.decimal_bytes
      rw [ite_eq_right hvne]
      simp only [bind_ok]
      change (do
        let digits' ← freshness.decimal_bytes_loop0 value d0 s0
        let i := alloc.vec.Vec.len digits'
        freshness.decimal_bytes_loop1 digits' o0 i) = _
      rw [hres0]
      simp only [bind_ok]
      change freshness.decimal_bytes_loop1 digits o0 i0 = Result.ok out
      rw [hres1]
    · rw [hout]
      have htakeall : digits.val.take i0.val = digits.val := by
        show digits.val.take digits.val.length = digits.val
        rw [List.take_length]
      rw [htakeall]
      simp only [o0, alloc.vec.Vec.new_val, List.nil_append]
      rw [hdigitsval]
      simp [hspec]


-- ---------------------------------------------------------------------------
-- Slices, v1 prefix, and colon range parsing.

private theorem split_at_exact {α : Type} (xs : Slice α) (i : Std.Usize)
    (h : i.val ≤ xs.val.length) :
    core.slice.Slice.split_at xs i =
      .ok (⟨xs.val.take i.val, by
              rw [List.length_take]
              exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) xs.bound⟩,
           ⟨xs.val.drop i.val, by
              rw [List.length_drop]
              exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) xs.bound⟩) := by
  unfold core.slice.Slice.split_at
  rw [ite_eq_left h]
  exact congrArg (fun t => Result.ok (_, t)) (Slice.val_inj (suffix_eq_drop _ _))

private theorem take_prefix_eq {α : Type} (l : List α) (a : Slice α) (b : Slice α)
    (happ : a.val ++ b.val = l) (hlen : a.val.length = a.val.length) :
    (a.val ++ b.val).take a.val.length = a.val := by
  rw [List.take_left]

theorem subslice_exact (bytes : Slice Std.U8) (start stop : Std.Usize)
    (hlo : start.val ≤ stop.val) (hhi : stop.val ≤ bytes.val.length) :
    ∃ part : Slice Std.U8, freshness.subslice bytes start stop = .ok part ∧
      part.val = (bytes.val.drop start.val).take (stop.val - start.val) := by
  have hstart : start.val ≤ bytes.val.length := by omega
  have htail : core.slice.Slice.split_at bytes start =
      .ok (⟨bytes.val.take start.val, by
              rw [List.length_take]
              exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) bytes.bound⟩,
           ⟨bytes.val.drop start.val, by
              rw [List.length_drop]
              exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) bytes.bound⟩) :=
    split_at_exact bytes start hstart
  have hsub_bound : stop.val - start.val < UScalarTy.Usize.size := by
    have := stop.bound; omega
  have hsub : stop - start = Result.ok (⟨stop.val - start.val, hsub_bound⟩ : Std.Usize) :=
    UScalar.sub_of_le stop start hlo
  have htake_le : (⟨stop.val - start.val, hsub_bound⟩ : Std.Usize).val ≤
      (bytes.val.drop start.val).length := by
    change stop.val - start.val ≤ (bytes.val.drop start.val).length
    rw [List.length_drop]
    omega
  have hsecond := split_at_exact
    (⟨bytes.val.drop start.val, by
      rw [List.length_drop]; exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) bytes.bound⟩ : Slice Std.U8)
    ⟨stop.val - start.val, hsub_bound⟩ htake_le
  let part : Slice Std.U8 :=
    ⟨(bytes.val.drop start.val).take (stop.val - start.val), by
      rw [List.length_take]
      have h1 : (bytes.val.drop start.val).length ≤ bytes.val.length := by
        rw [List.length_drop]; exact Nat.sub_le _ _
      exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.min_le_right _ _) h1) bytes.bound⟩
  have hbody : freshness.subslice bytes start stop = .ok part := by
    unfold freshness.subslice
    simp only [htail, bind_ok, hsub, hsecond]
    apply congrArg Result.ok
    apply Slice.val_inj
    rfl
  exact ⟨part, hbody, rfl⟩

theorem is_v1_bytes_exact (b : Slice Std.U8) :
    freshness.is_v1_bytes b = .ok (decide (b.val = [⟨118, by decide⟩, ⟨49, by decide⟩])) := by
  rcases b with ⟨xs, hbound⟩
  cases xs with
  | nil =>
    simp [freshness.is_v1_bytes, Slice.len]
  | cons x xs =>
    cases xs with
    | nil =>
      simp [freshness.is_v1_bytes, Slice.len]
    | cons y ys =>
      cases ys with
      | nil =>
        have hidx0 : Slice.index_usize (⟨[x, y], hbound⟩ : Slice Std.U8) (⟨0, by decide⟩) = .ok x :=
          Slice.index_usize_of_lt _ _ (by show 0 < 2; decide)
        have hidx1 : Slice.index_usize (⟨[x, y], hbound⟩ : Slice Std.U8) (⟨1, by decide⟩) = .ok y :=
          Slice.index_usize_of_lt _ _ (by show 1 < 2; decide)
        have hnot2 : (Slice.len (⟨[x, y], hbound⟩ : Slice Std.U8) != (⟨2, by decide⟩ : Std.Usize)) = false := by
          have heq : Slice.len (⟨[x, y], hbound⟩ : Slice Std.U8) = (⟨2, by decide⟩ : Std.Usize) := by
            apply UScalar.val_inj; rfl
          simp [bne_eq_false_iff_eq, heq]
        unfold freshness.is_v1_bytes
        simp only [hnot2, Bool.false_eq_true, ite_false, hidx0, hidx1, bind_ok]
        by_cases hx : x.val = 118 <;> by_cases hy : y.val = 49 <;>
          simp [u8_eq_iff_val, hx, hy]
      | cons z zs =>
        have hlenne : Slice.len (⟨x :: y :: z :: zs, hbound⟩ : Slice Std.U8) ≠
            (⟨2, by decide⟩ : Std.Usize) := by
          intro hh
          have hv := congrArg UScalar.val hh
          change zs.length + 3 = 2 at hv
          omega
        have hbne : (Slice.len (⟨x :: y :: z :: zs, hbound⟩ : Slice Std.U8) !=
            (⟨2, by decide⟩ : Std.Usize)) = true := bne_iff_ne.mpr hlenne
        have hneq : (x :: y :: z :: zs : List Std.U8) ≠
            [⟨118, by decide⟩, ⟨49, by decide⟩] := by
          intro hh
          have hv := congrArg List.length hh
          simp at hv
        unfold freshness.is_v1_bytes
        simp only [hbne, ite_true]
        have hdec : decide ((x :: y :: z :: zs : List Std.U8) =
            [⟨118, by decide⟩, ⟨49, by decide⟩]) = false := decide_eq_false hneq
        simp [hdec]


-- ---------------------------------------------------------------------------
-- Colon range parser invariants.

def RangeGood (bytes : List Std.U8) (ranges : List (Std.Usize × Std.Usize)) : Prop :=
  ∀ p ∈ ranges, p.1.val ≤ p.2.val ∧ p.2.val ≤ bytes.length

private def prLoopBody (bytes : Slice Std.U8)
    (s : alloc.vec.Vec (Std.Usize × Std.Usize) × (Std.Usize × Std.Usize)) :
    Result (ControlFlow (alloc.vec.Vec (Std.Usize × Std.Usize) × (Std.Usize × Std.Usize))
      (alloc.vec.Vec (Std.Usize × Std.Usize) × Std.Usize)) :=
  freshness.parse_token_ranges_loop.body bytes s.1 s.2.1 s.2.2

private theorem parse_token_ranges_loop_runs (bytes : Slice Std.U8)
    (hcap : bytes.val.length + 1 < UScalarTy.Usize.size) :
    ∀ (rest : List Std.U8) (ranges : alloc.vec.Vec (Std.Usize × Std.Usize))
      (start i : Std.Usize),
      bytes.val.drop i.val = rest →
      i.val ≤ bytes.val.length →
      start.val ≤ i.val →
      ranges.val.length ≤ i.val →
      RangeGood bytes.val ranges.val →
      ∃ (out : alloc.vec.Vec (Std.Usize × Std.Usize)) (st : Std.Usize) (n : Nat),
        n ≤ rest.length + 1 ∧
        Runs (prLoopBody bytes) (ranges, (start, i)) n (.ok (out, st)) ∧
        start.val ≤ st.val ∧ st.val ≤ bytes.val.length ∧
        st.val ≤ i.val + rest.length ∧
        out.val.length ≤ bytes.val.length ∧
        RangeGood bytes.val out.val := by
  intro rest
  induction rest with
  | nil =>
    intro ranges start i hdrop hi hstart hrlen hgood
    have hlen : i.val = bytes.val.length := by
      have := List.drop_eq_nil_iff.mp hdrop
      omega
    have hnot : ¬ (i < Slice.len bytes) := by
      show ¬ i.val < bytes.val.length; omega
    have hbody : prLoopBody bytes (ranges, (start, i)) =
        .ok (ControlFlow.done (ranges, start)) := by
      unfold prLoopBody freshness.parse_token_ranges_loop.body
      simp only [hnot, ite_false, bind_ok]
    refine ⟨ranges, start, 1, by simp, Runs.done hbody, ?_, ?_, ?_, ?_, ?_⟩
    · exact Nat.le_refl _
    · exact Nat.le_trans hstart hi
    · omega
    · omega
    · exact hgood
  | cons x rest ih =>
    intro ranges start i hdrop hi hstart hrlen hgood
    have hpos : i.val < bytes.val.length := by
      have hl := congrArg List.length hdrop
      simp at hl
      omega
    have hxhead : bytes.val[i.val]'hpos = x := by
      have hget : bytes.val[i.val]? = some x := by
        rw [← List.head?_drop, hdrop]; rfl
      rw [List.getElem?_eq_getElem hpos] at hget
      exact Option.some.inj hget
    have hdrop1 : bytes.val.drop (i.val + 1) = rest := by
      have htail := congrArg List.tail hdrop
      rw [List.tail_drop] at htail
      simpa using htail
    have hcond : i < Slice.len bytes := hpos
    have hidx : Slice.index_usize bytes i = .ok x := by
      simpa [hxhead] using Slice.index_usize_of_lt bytes i hpos
    have hi1safe : i.val + 1 < UScalarTy.Usize.size := by
      have := bytes.bound; omega
    let i1 : Std.Usize := ⟨i.val + 1, hi1safe⟩
    have haddI : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok i1 := by
      have := UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) (by
        change i.val + 1 < UScalarTy.Usize.size; exact hi1safe)
      simpa [i1] using this
    by_cases hcolon : x = (⟨58, by decide⟩ : Std.U8)
    · have hpushcap : ranges.val.length + 1 < UScalarTy.Usize.size := by
        have := bytes.bound; omega
      let ranges2 : alloc.vec.Vec (Std.Usize × Std.Usize) :=
        ⟨ranges.val ++ [(start, i)], by
          have := hpushcap; simpa using this⟩
      have hpush : alloc.vec.Vec.push ranges (start, i) = Result.ok ranges2 :=
        alloc.vec.Vec.push_eq_ok_iff.mpr rfl
      have hbody : prLoopBody bytes (ranges, (start, i)) =
          .ok (ControlFlow.cont (ranges2, (i1, i1))) := by
        unfold prLoopBody freshness.parse_token_ranges_loop.body
        simp only [hcond, ite_true, bind_ok, hidx, hcolon, hpush, haddI]
      have hdrop1' : bytes.val.drop i1.val = rest := by
        change bytes.val.drop (i.val + 1) = rest; exact hdrop1
      have hi1le : i1.val ≤ bytes.val.length := by
        change i.val + 1 ≤ bytes.val.length; omega
      have hstart2le : i1.val ≤ i1.val := Nat.le_refl _
      have hrlen2 : ranges2.val.length ≤ i1.val := by
        have hlen2 : ranges2.val.length = ranges.val.length + 1 := by simp [ranges2]
        change ranges2.val.length ≤ i.val + 1
        omega
      have hgood2 : RangeGood bytes.val ranges2.val := by
        intro p hp
        rw [show ranges2.val = ranges.val ++ [(start, i)] from rfl] at hp
        rcases List.mem_append.mp hp with hpold | hpnew
        · exact hgood p hpold
        · simp at hpnew
          subst hpnew
          exact ⟨hstart, Nat.le_of_lt hpos⟩
      obtain ⟨out, st, n, hn, run, hst1, hst2, hst3, houtlen, hgoodout⟩ :=
        ih ranges2 i1 i1 hdrop1' hi1le hstart2le hrlen2 hgood2
      refine ⟨out, st, n + 1, ?_, Runs.cont hbody run, ?_, hst2, ?_, houtlen, hgoodout⟩
      · simp only [List.length_cons]; omega
      · have hs2 : start.val ≤ i1.val := by
          change start.val ≤ i.val + 1; omega
        exact Nat.le_trans hs2 hst1
      · have hi1v : i1.val = i.val + 1 := rfl
        simp only [List.length_cons]
        omega
    · have hbody : prLoopBody bytes (ranges, (start, i)) =
          .ok (ControlFlow.cont (ranges, (start, i1))) := by
        unfold prLoopBody freshness.parse_token_ranges_loop.body
        simp only [hcond, ite_true, bind_ok, hidx, hcolon, Bool.false_eq_true, ite_false,
          haddI]
      have hdrop1' : bytes.val.drop i1.val = rest := by
        change bytes.val.drop (i.val + 1) = rest; exact hdrop1
      have hi1le : i1.val ≤ bytes.val.length := by
        change i.val + 1 ≤ bytes.val.length; omega
      have hstartle1 : start.val ≤ i1.val := by
        change start.val ≤ i.val + 1; omega
      have hrlen1 : ranges.val.length ≤ i1.val := by
        change ranges.val.length ≤ i.val + 1; omega
      obtain ⟨out, st, n, hn, run, hst1, hst2, hst3, houtlen, hgoodout⟩ :=
        ih ranges start i1 hdrop1' hi1le hstartle1 hrlen1 hgood
      refine ⟨out, st, n + 1, ?_, Runs.cont hbody run, ?_, hst2, ?_, houtlen, hgoodout⟩
      · simp only [List.length_cons]; omega
      · exact hst1
      · have hi1v : i1.val = i.val + 1 := rfl
        simp only [List.length_cons]
        omega

theorem parse_token_ranges_invariant (bytes : Slice Std.U8)
    (hcap : bytes.val.length + 1 < UScalarTy.Usize.size) :
    ∃ ranges : alloc.vec.Vec (Std.Usize × Std.Usize),
      freshness.parse_token_ranges bytes = .ok ranges ∧
      RangeGood bytes.val ranges.val ∧
      ranges.val.length ≤ bytes.val.length + 1 ∧
      ranges.val ≠ [] := by
  let empty : alloc.vec.Vec (Std.Usize × Std.Usize) := alloc.vec.Vec.new _
  let z : Std.Usize := ⟨0, by decide⟩
  obtain ⟨out, st, n, hn, run, hst1, hst2, _, houtlen, hgoodout⟩ :=
    parse_token_ranges_loop_runs bytes hcap bytes.val empty z z rfl
      (Nat.zero_le _) (Nat.zero_le _) (by simp [empty, z])
      (by intro p hp; simp [empty] at hp)
  have hiter : freshness.parse_token_ranges_loop bytes empty z z =
      iterate (prLoopBody bytes) (LoopBound.steps (empty, (z, z))) (empty, (z, z)) := by
    unfold freshness.parse_token_ranges_loop
    change Aeneas.Bounded.loop (fun (ranges1, start1, i1) =>
      freshness.parse_token_ranges_loop.body bytes ranges1 start1 i1)
      (empty, (z, z)) = _
    unfold Aeneas.Bounded.loop
    rfl
  have hsteps : n ≤ LoopBound.steps (empty, (z, z)) := by
    -- The generated loop bound uses the (start, i) pair projection; determine it by reduction.
    simp only [LoopBound.steps]
    change n ≤ UScalarTy.Usize.size - z.val
    have hz : z.val = 0 := rfl
    rw [hz]
    have hl := bytes.bound
    have hn' : n ≤ bytes.val.length + 1 := by
      have := hn; simpa using this
    omega
  have hresloop : freshness.parse_token_ranges_loop bytes empty z z = .ok (out, st) := by
    rw [hiter]
    exact run.iterate_eq hsteps
  have hpushcap : out.val.length + 1 < UScalarTy.Usize.size := by
    have := bytes.bound; omega
  let lastPair : Std.Usize × Std.Usize := (st, Slice.len bytes)
  let ranges : alloc.vec.Vec (Std.Usize × Std.Usize) :=
    ⟨out.val ++ [lastPair], by
      have := hpushcap; simpa using this⟩
  have hpush : alloc.vec.Vec.push out lastPair = Result.ok ranges :=
    alloc.vec.Vec.push_eq_ok_iff.mpr rfl
  have hgood : RangeGood bytes.val ranges.val := by
    intro p hp
    rw [show ranges.val = out.val ++ [lastPair] from rfl] at hp
    rcases List.mem_append.mp hp with hpold | hpnew
    · exact hgoodout p hpold
    · simp at hpnew
      subst hpnew
      exact ⟨hst2, Nat.le_refl _⟩
  have hlen : ranges.val.length ≤ bytes.val.length + 1 := by
    have hrlen : ranges.val.length = out.val.length + 1 := by simp [ranges]
    omega
  have hne : ranges.val ≠ [] := by simp [ranges]
  have hbody : freshness.parse_token_ranges bytes = .ok ranges := by
    unfold freshness.parse_token_ranges
    change (do
      let pair ← freshness.parse_token_ranges_loop bytes empty z z
      alloc.vec.Vec.push pair.1 (pair.2, Slice.len bytes)) = .ok ranges
    rw [hresloop]
    simp only [bind_ok]
    exact hpush
  exact ⟨ranges, hbody, hgood, hlen, hne⟩

instance (bytes : Slice Std.U8) : Decidable (CanonicalDecimalBytes bytes.val) := by
  unfold CanonicalDecimalBytes
  infer_instance

theorem decimal_component_total (bytes : Slice Std.U8) :
    ∃ o : Option Std.U64, freshness.decimal_component bytes = .ok o := by
  by_cases h : CanonicalDecimalBytes bytes.val
  · obtain ⟨v, eq, _⟩ := (decimal_component_canonical bytes).1 h
    exact ⟨some v, eq⟩
  · have eq := (decimal_component_canonical bytes).2 h
    exact ⟨none, eq⟩

-- ---------------------------------------------------------------------------
-- Totality combinators and token-parts totality.

private def Total {α : Type} (r : Result α) : Prop := ∃ a, r = .ok a

private theorem total_ok {α : Type} (a : α) : Total (.ok a) := ⟨a, rfl⟩

private theorem total_bind {α β : Type} {r : Result α} {k : α → Result β}
    (hr : Total r) (hk : ∀ a, Total (k a)) : Total (do
      let x ← r
      k x) := by
  obtain ⟨a, rfl⟩ := hr
  exact hk a

private theorem total_ite {α : Type} (c : Prop) [Decidable c]
    {a b : Result α} (ha : Total a) (hb : Total b) :
    Total (if c then a else b) := by
  by_cases h : c
  · rw [ite_eq_left h]; exact ha
  · rw [ite_eq_right h]; exact hb

private theorem total_match_option {α β : Type} (o : Option β)
    (noneV : Result α) (someF : β → Result α)
    (hnone : Total noneV) (hsome : ∀ x, Total (someF x)) :
    Total (match o with | none => noneV | some x => someF x) := by
  cases o with
  | none => exact hnone
  | some x => exact hsome x

private theorem total_match_result {α β ε : Type} (r : core.result.Result β ε)
    (okF : β → Result α) (errF : ε → Result α)
    (hok : ∀ x, Total (okF x)) (herr : ∀ e, Total (errF e)) :
    Total (match r with
      | .Ok x => okF x
      | .Err e => errF e) := by
  cases r with
  | Ok x => exact hok x
  | Err e => exact herr e

private theorem range_index_ok (ranges : alloc.vec.Vec (Std.Usize × Std.Usize))
    (k : Std.Usize) (hk : k.val < ranges.val.length) :
    ∃ p : Std.Usize × Std.Usize,
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize × Std.Usize))
        ranges k = .ok p ∧ p ∈ ranges.val := by
  refine ⟨ranges.val[k.val]'hk, ?_, List.getElem_mem hk⟩
  simp only [alloc.vec.Vec.index, alloc.vec.Vec.deref_eq]
  exact Slice.index_usize_of_lt ranges k hk

private theorem subslice_range_total (bytes : Slice Std.U8)
    (start stop : Std.Usize) (hlo : start.val ≤ stop.val)
    (hhi : stop.val ≤ bytes.val.length) :
    ∃ f : Slice Std.U8, freshness.subslice bytes start stop = .ok f ∧
      f.val.length ≤ bytes.val.length := by
  obtain ⟨f, hf, hfval⟩ := subslice_exact bytes start stop hlo hhi
  refine ⟨f, hf, ?_⟩
  rw [hfval]
  rw [List.length_take]
  have h1 : (bytes.val.drop start.val).length ≤ bytes.val.length := by
    rw [List.length_drop]; exact Nat.sub_le _ _
  exact Nat.le_trans (Nat.min_le_right _ _) h1

private theorem text_parse_total (bytes : Slice Std.U8) :
    ∃ r, name.Text.parse bytes = .ok r := by
  rcases Utf8.parse_total bytes with ⟨_, eq⟩ | ⟨_, eq⟩
  · exact ⟨_, eq⟩
  · exact ⟨_, eq⟩

private theorem token_parts_total_aux (token : name.Text)
    (hcap : token.val.length + 1 < UScalarTy.Usize.size) :
    ∃ o, freshness.token_parts token = .ok o := by
  change Total (freshness.token_parts token)
  have hbytes : name.Text.as_bytes token = .ok token := rfl
  obtain ⟨ranges, hranges, hgood, hrlen, hne⟩ :=
    parse_token_ranges_invariant token hcap
  unfold freshness.token_parts
  rw [hbytes]
  simp only [bind_ok]
  rw [hranges]
  simp only [bind_ok]
  by_cases hr4 : ranges.val.length = 4
  · have hlen4 : alloc.vec.Vec.len ranges = (⟨4, by decide⟩ : Std.Usize) :=
      UScalar.val_inj hr4
    have hbne : (alloc.vec.Vec.len ranges != (⟨4, by decide⟩ : Std.Usize)) = false := by
      simp [bne_eq_false_iff_eq, hlen4]
    simp only [hbne, Bool.false_eq_true, ite_false]
    obtain ⟨⟨lo0, hi0⟩, hidx0, hmem0⟩ :=
      range_index_ok ranges (⟨0, by decide⟩) (by show 0 < ranges.val.length; omega)
    obtain ⟨⟨lo1, hi1⟩, hidx1, hmem1⟩ :=
      range_index_ok ranges (⟨1, by decide⟩) (by show 1 < ranges.val.length; omega)
    obtain ⟨⟨lo2, hi2⟩, hidx2, hmem2⟩ :=
      range_index_ok ranges (⟨2, by decide⟩) (by show 2 < ranges.val.length; omega)
    obtain ⟨⟨lo3, hi3⟩, hidx3, hmem3⟩ :=
      range_index_ok ranges (⟨3, by decide⟩) (by show 3 < ranges.val.length; omega)
    have hb0p := hgood (lo0, hi0) hmem0
    have hb1p := hgood (lo1, hi1) hmem1
    have hb2p := hgood (lo2, hi2) hmem2
    have hb3p := hgood (lo3, hi3) hmem3
    obtain ⟨f0, hf0, hf0len⟩ := subslice_range_total token lo0 hi0 hb0p.1 hb0p.2
    obtain ⟨f1, hf1, hf1len⟩ := subslice_range_total token lo1 hi1 hb1p.1 hb1p.2
    obtain ⟨f2, hf2, hf2len⟩ := subslice_range_total token lo2 hi2 hb2p.1 hb2p.2
    obtain ⟨f3, hf3, hf3len⟩ := subslice_range_total token lo3 hi3 hb3p.1 hb3p.2
    obtain ⟨b0, hb0⟩ : ∃ b, freshness.is_v1_bytes f0 = .ok b :=
      ⟨_, is_v1_bytes_exact f0⟩
    have hf1cap : f1.val.length + 1 < UScalarTy.Usize.size := by omega
    obtain ⟨b1, hb1⟩ : ∃ b, freshness.authority_valid f1 = .ok b :=
      authority_valid_total f1 hf1cap
    obtain ⟨o2, ho2⟩ : ∃ o, freshness.decimal_component f2 = .ok o :=
      decimal_component_total f2
    obtain ⟨o3, ho3⟩ : ∃ o, freshness.decimal_component f3 = .ok o :=
      decimal_component_total f3
    obtain ⟨r1, hr1⟩ : ∃ r, name.Text.parse f1 = .ok r := text_parse_total f1
    -- Rewrite all deterministic subcomputations.
    simp only [hidx0, hidx1, hidx2, hidx3, hf0, hf1, hf2, hf3,
      hb0, hb1, ho2, ho3, hr1, bind_ok]
    -- Finish by the totality combinators on the remaining branch structure.
    apply total_ite
    · apply total_ite
      · cases o2 with
        | none => exact total_ok none
        | some value =>
          apply total_ite
          · exact total_ok none
          · cases o3 with
            | none => exact total_ok none
            | some value1 =>
              cases r1 with
              | Ok authority => exact total_ok _
              | Err error => exact total_ok none
      · exact total_ok none
    · exact total_ok none
  · have hlenne : alloc.vec.Vec.len ranges ≠ (⟨4, by decide⟩ : Std.Usize) := by
      intro h; apply hr4; exact congrArg UScalar.val h
    have hbne : (alloc.vec.Vec.len ranges != (⟨4, by decide⟩ : Std.Usize)) = true :=
      bne_iff_ne.mpr hlenne
    simp only [hbne, ite_true]
    exact ⟨none, rfl⟩

-- ---------------------------------------------------------------------------
-- Revision validity and parse_token.

theorem revision_valid_exact (r : freshness.Revision) (b : Bool)
    (hcap : r.authority.val.length + 1 < UScalarTy.Usize.size) :
    freshness.Revision.valid r = .ok b ↔
      (b = true ↔ AuthorityValid r.authority.val ∧ 0 < r.epoch.val ∧
        r.epoch.val ≤ 9007199254740991 ∧ r.counter.val ≤ 9007199254740991) := by
  by_cases hA : AuthorityValid r.authority.val
  · have ha : freshness.authority_valid r.authority = .ok true :=
      (authority_valid_exact r.authority hcap true).mpr (by simp [hA])
    obtain ⟨out, hout, hiff⟩ := FreshnessLaws.revision_valid_exact r true ha
    rw [hout]
    have hout_true : out = true ↔
        0 < r.epoch.val ∧ r.epoch.val ≤ 9007199254740991 ∧
        r.counter.val ≤ 9007199254740991 := by
      simpa [hA] using hiff
    cases b <;> cases out <;> simp_all
  · have ha : freshness.authority_valid r.authority = .ok false :=
      (authority_valid_exact r.authority hcap false).mpr (by simp [hA])
    obtain ⟨out, hout, hiff⟩ := FreshnessLaws.revision_valid_exact r false ha
    have hout_false : out = false := by cases out <;> simp_all
    rw [hout, hout_false]
    cases b <;> simp [hA]

theorem revision_valid_total (r : freshness.Revision)
    (hcap : r.authority.val.length + 1 < UScalarTy.Usize.size) :
    ∃ b, freshness.Revision.valid r = .ok b := by
  by_cases hA : AuthorityValid r.authority.val
  · by_cases he : 0 < r.epoch.val
    · by_cases hm : r.epoch.val ≤ 9007199254740991
      · by_cases hc : r.counter.val ≤ 9007199254740991
        · exact ⟨true, (revision_valid_exact r true hcap).mpr (by simp [hA, he, hm, hc])⟩
        · exact ⟨false, (revision_valid_exact r false hcap).mpr (by simp [hc])⟩
      · exact ⟨false, (revision_valid_exact r false hcap).mpr (by simp [hm])⟩
    · exact ⟨false, (revision_valid_exact r false hcap).mpr (by simp [he])⟩
  · exact ⟨false, (revision_valid_exact r false hcap).mpr (by simp [hA])⟩

theorem revision_parse_token_eval (token : name.Text) :
    freshness.Revision.parse_token token =
      (match freshness.token_parts token with
       | .ok none => .ok none
       | .ok (some p) => .ok (some ⟨p.1, p.2.1, p.2.2⟩)
       | .fail e => .fail e
       | .exhausted => .exhausted) := by
  unfold freshness.Revision.parse_token
  cases h : freshness.token_parts token with
  | ok o =>
    cases o with
    | none => rfl
    | some p =>
      rcases p with ⟨a, e, c⟩
      rfl
  | fail e => rfl
  | exhausted => rfl

theorem revision_parse_token_total (token : name.Text)
    (hcap : token.val.length + 1 < UScalarTy.Usize.size) :
    ∃ o : Option freshness.Revision, freshness.Revision.parse_token token = .ok o := by
  obtain ⟨parts, hparts⟩ := token_parts_total_aux token hcap
  rw [revision_parse_token_eval, hparts]
  cases parts with
  | none => exact ⟨none, rfl⟩
  | some p =>
    rcases p with ⟨a, e, c⟩
    exact ⟨some ⟨a, e, c⟩, rfl⟩

theorem revision_parse_token_exact (token : name.Text) (o : Option freshness.Revision) :
    freshness.Revision.parse_token token = .ok o ↔
      (match freshness.token_parts token with
       | .ok none => o = none
       | .ok (some p) => o = some ⟨p.1, p.2.1, p.2.2⟩
       | .fail e => False
       | .exhausted => False) := by
  rw [revision_parse_token_eval]
  cases h : freshness.token_parts token with
  | ok o0 =>
    cases o0 with
    | none => cases o <;> simp
    | some p =>
      rcases p with ⟨a, e, c⟩
      cases o with
      | none => simp
      | some r =>
        rcases r with ⟨ra, re, rc⟩
        simp only [Option.some.injEq, Result.ok.injEq, freshness.Revision.mk.injEq]
        constructor
        · intro h; obtain ⟨h1, h2, h3⟩ := h; exact ⟨h1.symm, h2.symm, h3.symm⟩
        · intro h; obtain ⟨h1, h2, h3⟩ := h; exact ⟨h1.symm, h2.symm, h3.symm⟩
  | fail e => cases o <;> simp
  | exhausted => cases o <;> simp

theorem revision_parse_token_none_iff (token : name.Text) :
    freshness.Revision.parse_token token = .ok none ↔
      freshness.token_parts token = .ok none := by
  rw [revision_parse_token_exact]
  cases h : freshness.token_parts token with
  | ok o =>
    cases o with
    | none => simp
    | some p => rcases p with ⟨a, e, c⟩; simp
  | fail e => simp
  | exhausted => simp

-- ---------------------------------------------------------------------------
-- Revision token construction.

private theorem decimalBytesSpec_length_le16 (v : Std.U64)
    (hv : v.val ≤ 9007199254740991) :
    (DecimalBytesSpec v.val).length ≤ 16 := by
  by_cases h0 : v.val = 0
  · rw [h0, decimalBytesSpec_zero]; simp
  · rw [decimalBytesSpec_pos h0]
    apply decDigits_length_le v.val 16
    have hmax : (9007199254740991 : Nat) < 10 ^ 16 := by decide
    omega

def TokenBytes (r : freshness.Revision) : List Std.U8 :=
  [⟨118, by decide⟩, ⟨49, by decide⟩, ⟨58, by decide⟩] ++
    r.authority.val ++ [(⟨58, by decide⟩ : Std.U8)] ++
    DecimalBytesSpec r.epoch.val ++ [(⟨58, by decide⟩ : Std.U8)] ++
    DecimalBytesSpec r.counter.val

private theorem vec_extend_exact (v : alloc.vec.Vec Std.U8) (s : Slice Std.U8)
    (h : v.val.length + s.val.length < UScalarTy.Usize.size) :
    ∃ out : alloc.vec.Vec Std.U8,
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = .ok out ∧
      out.val = v.val ++ s.val := by
  refine ⟨⟨v.val ++ s.val, by simpa using h⟩, ?_, rfl⟩
  exact alloc.vec.Vec.extend_from_slice_of_identity (by intros; rfl) h rfl

private theorem vec_push_exact (v : alloc.vec.Vec Std.U8) (x : Std.U8)
    (h : v.val.length + 1 < UScalarTy.Usize.size) :
    ∃ out : alloc.vec.Vec Std.U8,
      alloc.vec.Vec.push v x = .ok out ∧ out.val = v.val ++ [x] := by
  refine ⟨⟨v.val ++ [x], by simpa using h⟩, ?_, rfl⟩
  exact alloc.vec.Vec.push_eq_ok_iff.mpr rfl

private theorem revision_token_valid_true_build (r : freshness.Revision)
    (hcap : r.authority.val.length + 37 < UScalarTy.Usize.size)
    (hvalid : freshness.Revision.valid r = .ok true) :
    ∃ tb : Slice Std.U8, tb.val = TokenBytes r ∧
      freshness.Revision.token r =
        (match name.Text.parse tb with
         | Result.ok (core.result.Result.Ok text) => Result.ok (some text)
         | Result.ok (core.result.Result.Err _) => Result.ok none
         | Result.fail e => Result.fail e
         | Result.exhausted => Result.exhausted) := by
  have hauth_cap : r.authority.val.length + 1 < UScalarTy.Usize.size := by omega
  have hiff : true = true ↔ AuthorityValid r.authority.val ∧ 0 < r.epoch.val ∧
      r.epoch.val ≤ 9007199254740991 ∧ r.counter.val ≤ 9007199254740991 :=
    (revision_valid_exact r true hauth_cap).mp hvalid
  obtain ⟨_, hepos, hem, hcm⟩ := hiff.mp rfl
  have hde_len : (DecimalBytesSpec r.epoch.val).length ≤ 16 :=
    decimalBytesSpec_length_le16 r.epoch hem
  have hdc_len : (DecimalBytesSpec r.counter.val).length ≤ 16 :=
    decimalBytesSpec_length_le16 r.counter hcm
  let prefList : List Std.U8 := [⟨118, by decide⟩, ⟨49, by decide⟩, ⟨58, by decide⟩]
  let pref : Slice Std.U8 := ⟨prefList, by decide⟩
  let v3 : alloc.vec.Vec Std.U8 := ⟨prefList, by decide⟩
  have hprefval : v3.val = prefList := rfl
  have hcap_empty_pref : (alloc.vec.Vec.new Std.U8).val.length + pref.val.length <
      UScalarTy.Usize.size := by
    show 0 + 3 < UScalarTy.Usize.size
    have : (0 : Nat) + 3 < UScalarTy.Usize.size := by decide
    exact this
  obtain ⟨b_pref, hb_pref, hb_pref_val⟩ := vec_extend_exact (alloc.vec.Vec.new Std.U8) pref hcap_empty_pref
  have hb_pref_val' : b_pref.val = prefList := by
    simpa [pref, prefList] using hb_pref_val
  have hcap_pref_auth : b_pref.val.length + r.authority.val.length <
      UScalarTy.Usize.size := by
    rw [hb_pref_val']
    show prefList.length + r.authority.val.length < UScalarTy.Usize.size
    simp [prefList]; omega
  obtain ⟨b_auth, hb_auth, hb_auth_val⟩ :=
    vec_extend_exact b_pref r.authority hcap_pref_auth
  have hb_auth_val' : b_auth.val = prefList ++ r.authority.val := by
    simpa [hb_pref_val'] using hb_auth_val
  have hpush_colon_cap : b_auth.val.length + 1 < UScalarTy.Usize.size := by
    rw [hb_auth_val']
    have hp : (prefList ++ r.authority.val).length = 3 + r.authority.val.length := by
      simp [prefList]; omega
    omega
  obtain ⟨b_colon, hb_colon, hb_colon_val⟩ :=
    vec_push_exact b_auth (⟨58, by decide⟩ : Std.U8) hpush_colon_cap
  have hb_colon_val' : b_colon.val = prefList ++ r.authority.val ++ [(⟨58, by decide⟩ : Std.U8)] := by
    rw [hb_colon_val, hb_auth_val', List.append_assoc]
  obtain ⟨vE, hvE, hvE_val⟩ := decimal_bytes_exact r.epoch
  have hdecEval : freshness.decimal_bytes r.epoch = .ok vE := hvE
  have hvEvalbytes : vE.val = DecimalBytesSpec r.epoch.val := hvE_val
  have hcap_ext_de : b_colon.val.length + vE.val.length < UScalarTy.Usize.size := by
    rw [hvEvalbytes]
    rw [hb_colon_val']
    have hp : (prefList ++ r.authority.val ++ [(⟨58, by decide⟩ : Std.U8)]).length =
        4 + r.authority.val.length := by
      simp [prefList]; omega
    rw [hp]
    omega
  obtain ⟨b_epoch, hb_epoch, hb_epoch_val⟩ := vec_extend_exact b_colon vE hcap_ext_de
  have hb_epoch_val' : b_epoch.val =
      prefList ++ r.authority.val ++ [(⟨58, by decide⟩ : Std.U8)] ++ DecimalBytesSpec r.epoch.val := by
    rw [hb_epoch_val, hb_colon_val', hvEvalbytes]
  have hpush_colon2_cap : b_epoch.val.length + 1 < UScalarTy.Usize.size := by
    rw [hb_epoch_val']
    have hp : (prefList ++ r.authority.val ++ [(⟨58, by decide⟩ : Std.U8)] ++
        DecimalBytesSpec r.epoch.val).length =
        4 + r.authority.val.length + (DecimalBytesSpec r.epoch.val).length := by
      simp [prefList]; omega
    rw [hp]; omega
  obtain ⟨b_colon2, hb_colon2, hb_colon2_val⟩ :=
    vec_push_exact b_epoch (⟨58, by decide⟩ : Std.U8) hpush_colon2_cap
  have hb_colon2_val' : b_colon2.val =
      prefList ++ r.authority.val ++ [(⟨58, by decide⟩ : Std.U8)] ++
        DecimalBytesSpec r.epoch.val ++ [(⟨58, by decide⟩ : Std.U8)] := by
    rw [hb_colon2_val, hb_epoch_val', List.append_assoc]
  obtain ⟨vC, hvC, hvC_val⟩ := decimal_bytes_exact r.counter
  have hdecCval : freshness.decimal_bytes r.counter = .ok vC := hvC
  have hvCvalbytes : vC.val = DecimalBytesSpec r.counter.val := hvC_val
  have hcap_final : b_colon2.val.length + vC.val.length < UScalarTy.Usize.size := by
    rw [hvCvalbytes]
    rw [hb_colon2_val']
    have hp : (prefList ++ r.authority.val ++ [(⟨58, by decide⟩ : Std.U8)] ++
        DecimalBytesSpec r.epoch.val ++ [(⟨58, by decide⟩ : Std.U8)]).length =
        5 + r.authority.val.length + (DecimalBytesSpec r.epoch.val).length := by
      simp [prefList]; omega
    rw [hp]; omega
  obtain ⟨b_final, hb_final, hb_final_val⟩ := vec_extend_exact b_colon2 vC hcap_final
  have hb_final_val' : b_final.val = TokenBytes r := by
    rw [hb_final_val, hb_colon2_val', hvCvalbytes]
    simp [TokenBytes, prefList, List.append_assoc]
  refine ⟨b_final, hb_final_val', ?_⟩
  -- Rewrite the generated token construction.
  unfold freshness.Revision.token
  rw [hvalid]
  simp only [bind_ok, ite_true]
  -- lift Array.to_slice and clone/extend steps
  simp only [lift, bind_ok]
  have harray : Array.to_slice (Array.make (⟨3, by decide⟩ : Std.Usize)
      [⟨118, by decide⟩, ⟨49, by decide⟩, ⟨58, by decide⟩]) = pref := by
    apply Slice.val_inj
    rfl
  simp only [harray, hb_pref, bind_ok]
  have hasbytes : name.Text.as_bytes r.authority = .ok r.authority := rfl
  simp only [hasbytes, bind_ok, hb_auth]
  simp only [hb_colon, bind_ok, hdecEval]
  simp only [alloc.vec.Vec.deref_eq, hb_epoch]
  simp only [hb_colon2, bind_ok, hdecCval]
  simp only [alloc.vec.Vec.deref_eq, hb_final, bind_ok]
  cases hp : name.Text.parse b_final with
  | ok res => cases res <;> rfl
  | fail e => rfl
  | exhausted => rfl

theorem revision_token_invalid (r : freshness.Revision)
    (hinvalid : freshness.Revision.valid r = .ok false) :
    freshness.Revision.token r = .ok none := by
  unfold freshness.Revision.token
  simp only [hinvalid, bind_ok, Bool.false_eq_true, ite_false]

theorem revision_token_valid_true_exact (r : freshness.Revision)
    (hcap : r.authority.val.length + 37 < UScalarTy.Usize.size)
    (hvalid : freshness.Revision.valid r = .ok true) (o : Option name.Text) :
    freshness.Revision.token r = .ok o ↔
      (Utf8Valid (TokenBytes r) ∧
        ∃ t : name.Text, o = some t ∧ t.val = TokenBytes r) ∨
      (¬ Utf8Valid (TokenBytes r) ∧ o = none) := by
  obtain ⟨tb, htbval, heval⟩ := revision_token_valid_true_build r hcap hvalid
  rw [heval]
  by_cases hutf : Utf8Valid (TokenBytes r)
  · have hutf' : Utf8Valid tb.val := by simpa [htbval] using hutf
    have hres : name.Text.parse tb = .ok (.Ok tb) := by
      rw [Utf8.parse_ok_iff tb]
      exact ⟨hutf', rfl⟩
    rw [hres]
    constructor
    · intro h
      left
      refine ⟨hutf, tb, ?_, htbval⟩
      exact (Result.ok.inj h).symm
    · rintro (⟨_, t, ht, htv⟩ | ⟨hn, _⟩)
      · rcases ht with rfl
        have hvals : t = tb := Slice.val_inj (by rw [htv, ← htbval])
        subst hvals
        rfl
      · exact (hn hutf).elim
  · have hutf' : ¬ Utf8Valid tb.val := by simpa [htbval] using hutf
    have hres : name.Text.parse tb = .ok (.Err .InvalidUtf8) := by
      rcases Utf8.parse_total tb with ⟨hv, heq⟩ | ⟨hnv, heq⟩
      · exact False.elim (hutf' hv)
      · exact heq
    rw [hres]
    constructor
    · intro h
      right
      refine ⟨hutf, ?_⟩
      exact (Result.ok.inj h).symm
    · rintro (⟨_, _⟩ | ⟨_, rfl⟩)
      · exact (hutf ‹_›).elim
      · rfl

theorem revision_token_total (r : freshness.Revision)
    (hcap : r.authority.val.length + 37 < UScalarTy.Usize.size) :
    ∃ o : Option name.Text, freshness.Revision.token r = .ok o := by
  have hauth_cap : r.authority.val.length + 1 < UScalarTy.Usize.size := by omega
  obtain ⟨b, hb⟩ := revision_valid_total r hauth_cap
  cases b with
  | false =>
    exact ⟨none, revision_token_invalid r hb⟩
  | true =>
    obtain ⟨tb, htbval, heval⟩ := revision_token_valid_true_build r hcap hb
    obtain ⟨res, hres⟩ := text_parse_total tb
    rw [heval, hres]
    cases res with
    | Ok text => exact ⟨some text, rfl⟩
    | Err error => exact ⟨none, rfl⟩

theorem revision_token_eval_cases (r : freshness.Revision)
    (hcap : r.authority.val.length + 37 < UScalarTy.Usize.size) :
    (freshness.Revision.valid r = .ok false ∧
      freshness.Revision.token r = .ok none) ∨
    (freshness.Revision.valid r = .ok true ∧
      ∃ tb : Slice Std.U8, tb.val = TokenBytes r ∧
        freshness.Revision.token r =
          (match name.Text.parse tb with
           | Result.ok (core.result.Result.Ok text) => Result.ok (some text)
           | Result.ok (core.result.Result.Err _) => Result.ok none
           | Result.fail e => Result.fail e
           | Result.exhausted => Result.exhausted)) := by
  have hauth_cap : r.authority.val.length + 1 < UScalarTy.Usize.size := by omega
  obtain ⟨b, hb⟩ := revision_valid_total r hauth_cap
  cases b with
  | false => exact Or.inl ⟨hb, revision_token_invalid r hb⟩
  | true =>
    obtain ⟨tb, htb, heval⟩ := revision_token_valid_true_build r hcap hb
    exact Or.inr ⟨hb, tb, htb, heval⟩

-- ---------------------------------------------------------------------------
-- Source fencing: exact branches and totality.

@[reducible] def FenceTokenResult (r : freshness.Revision) :
    Result (core.result.Result name.Text freshness.FenceError) :=
  match freshness.Revision.token r with
  | .ok (some token) => .ok (.Ok token)
  | .ok none => .ok (.Err .InvalidSource)
  | .fail e => .fail e
  | .exhausted => .exhausted

theorem source_fence_current_exact (token : name.Text) (floor : Option name.Text) :
    (token.val = [] →
      freshness.Source.fence (.Current token) floor = .ok (.Err .InvalidSource)) ∧
    (token.val ≠ [] →
      freshness.Source.fence (.Current token) floor = .ok (.Ok token)) := by
  constructor
  · intro h
    unfold freshness.Source.fence
    have hem : name.Text.is_empty token = .ok true := by rw [textIsEmpty]; simp [h]
    simp [freshness.Source.fence, hem]
  · intro h
    unfold freshness.Source.fence
    have hem : name.Text.is_empty token = .ok false := by rw [textIsEmpty]; simp [h]
    have hclone : name.Text.Insts.CoreCloneClone.clone token = .ok token := textClone token
    simp [freshness.Source.fence, hem, hclone]

theorem source_fence_current_total (token : name.Text) (floor : Option name.Text) :
    ∃ r, freshness.Source.fence (.Current token) floor = .ok r := by
  by_cases h : token.val = []
  · exact ⟨_, (source_fence_current_exact token floor).1 h⟩
  · exact ⟨_, (source_fence_current_exact token floor).2 h⟩

theorem source_fence_replica_invalid_revision (revision : freshness.Revision)
    (currentEpoch : Std.U64) (retired placeable : Bool) (floor : Option name.Text)
    (hinvalid : freshness.Revision.valid revision = .ok false) :
    freshness.Source.fence (.Replica revision currentEpoch retired placeable) floor =
      .ok (.Err .InvalidSource) :=
  FreshnessLaws.fence_replica_invalid_revision revision currentEpoch retired placeable floor hinvalid

theorem source_fence_replica_no_floor_token_result (revision : freshness.Revision)
    (currentEpoch : Std.U64) (retired : Bool) (placeable : Bool)
    (hvalid : freshness.Revision.valid revision = .ok true)
    (hretired : retired = false) (hlag : ¬ revision.epoch < currentEpoch) :
    (freshness.Source.fence (.Replica revision currentEpoch retired placeable) none =
      FenceTokenResult revision) := by
  unfold freshness.Source.fence
  simp only [hvalid, bind_ok, hretired, Bool.false_eq_true, ite_false]
  rw [ite_eq_right hlag]
  simp only [ite_true, bind_ok]
  unfold FenceTokenResult
  cases htok : freshness.Revision.token revision with
  | ok o => cases o <;> rfl
  | fail e => rfl
  | exhausted => rfl

theorem source_fence_replica_empty_floor_token_result (revision : freshness.Revision)
    (currentEpoch : Std.U64) (retired placeable : Bool) (text : name.Text)
    (hvalid : freshness.Revision.valid revision = .ok true)
    (hempty : text.val = []) (hretired : retired = false)
    (hlag : ¬ revision.epoch < currentEpoch) :
    freshness.Source.fence (.Replica revision currentEpoch retired placeable) (some text) =
      FenceTokenResult revision := by
  have hem : name.Text.is_empty text = .ok true := by rw [textIsEmpty]; simp [hempty]
  unfold freshness.Source.fence
  simp only [hvalid, bind_ok, hem, ite_true, hretired, Bool.false_eq_true, ite_false]
  rw [ite_eq_right hlag]
  unfold FenceTokenResult
  cases htok : freshness.Revision.token revision with
  | ok o => cases o <;> rfl
  | fail e => rfl
  | exhausted => rfl

theorem source_fence_replica_floor_parse_none (revision : freshness.Revision)
    (currentEpoch : Std.U64) (retired placeable : Bool) (text : name.Text)
    (hvalid : freshness.Revision.valid revision = .ok true)
    (hne : text.val ≠ [])
    (hparse : freshness.Revision.parse_token text = .ok none) :
    freshness.Source.fence (.Replica revision currentEpoch retired placeable) (some text) =
      .ok (.Err .InvalidFloor) := by
  have hem : name.Text.is_empty text = .ok false := by rw [textIsEmpty]; simp [hne]
  unfold freshness.Source.fence
  simp only [hvalid, bind_ok, hem, Bool.false_eq_true, ite_false, bind_ok, hparse,
    ite_true]

theorem source_fence_replica_floor_parse_total_fail (revision : freshness.Revision)
    (currentEpoch : Std.U64) (retired placeable : Bool) (text : name.Text)
    (hvalid : freshness.Revision.valid revision = .ok true)
    (hne : text.val ≠ [])
    (e : Error)
    (hparse : freshness.Revision.parse_token text = .fail e) :
    freshness.Source.fence (.Replica revision currentEpoch retired placeable) (some text) =
      .fail e := by
  have hem : name.Text.is_empty text = .ok false := by rw [textIsEmpty]; simp [hne]
  unfold freshness.Source.fence
  simp only [hvalid, bind_ok, hem, Bool.false_eq_true, ite_false, bind_ok, hparse,
    bind_fail, ite_true]

theorem source_fence_replica_floor_exhausted (revision : freshness.Revision)
    (currentEpoch : Std.U64) (retired placeable : Bool) (text : name.Text)
    (hvalid : freshness.Revision.valid revision = .ok true)
    (hne : text.val ≠ [])
    (hparse : freshness.Revision.parse_token text = .exhausted) :
    freshness.Source.fence (.Replica revision currentEpoch retired placeable) (some text) =
      .exhausted := by
  have hem : name.Text.is_empty text = .ok false := by rw [textIsEmpty]; simp [hne]
  unfold freshness.Source.fence
  simp only [hvalid, bind_ok, hem, Bool.false_eq_true, ite_false, bind_ok, hparse,
    bind_exhausted, ite_true]

theorem source_fence_replica_parsed_unavailable (revision : freshness.Revision)
    (currentEpoch : Std.U64) (retired placeable : Bool) (text : name.Text)
    (req : freshness.Revision)
    (hvalid : freshness.Revision.valid revision = .ok true)
    (hne : text.val ≠ [])
    (hparse : freshness.Revision.parse_token text = .ok (some req))
    (havail : retired = true ∨ revision.epoch < currentEpoch) :
    freshness.Source.fence (.Replica revision currentEpoch retired placeable) (some text) =
      .ok (.Err .Unavailable) := by
  have hem : name.Text.is_empty text = .ok false := by rw [textIsEmpty]; simp [hne]
  unfold freshness.Source.fence
  simp only [hvalid, bind_ok, hem, Bool.false_eq_true, ite_false, bind_ok, hparse]
  rcases havail with hret | hlag
  · simp [hret]
  · by_cases hret : retired = true
    · simp [hret]
    · have hrf : retired = false := by cases retired <;> simp_all
      simp only [hrf, Bool.false_eq_true, ite_false, hlag, ite_true]

theorem source_fence_replica_parsed_same_epoch_ahead (revision : freshness.Revision)
    (currentEpoch : Std.U64) (retired placeable : Bool) (text : name.Text)
    (req : freshness.Revision)
    (hvalid : freshness.Revision.valid revision = .ok true)
    (hne : text.val ≠ [])
    (hparse : freshness.Revision.parse_token text = .ok (some req))
    (hret : retired = false) (hlag : ¬ revision.epoch < currentEpoch)
    (hsame : req.authority = revision.authority)
    (hahead : req.epoch > revision.epoch) :
    freshness.Source.fence (.Replica revision currentEpoch retired placeable) (some text) =
      .ok (.Err .Unavailable) := by
  have hem : name.Text.is_empty text = .ok false := by rw [textIsEmpty]; simp [hne]
  have heq : name.Text.Insts.CoreCmpPartialEqText.eq req.authority revision.authority =
      .ok true := by
    rw [textEquality]; simp [hsame]
  unfold freshness.Source.fence
  simp only [hvalid, bind_ok, hem, Bool.false_eq_true, ite_false, bind_ok, hparse,
    hret, ite_false, ite_eq_right hlag, heq, ite_true, hahead]

theorem source_fence_replica_parsed_same_placeable_counter_ahead
    (revision : freshness.Revision) (currentEpoch : Std.U64) (retired placeable : Bool)
    (text : name.Text) (req : freshness.Revision)
    (hvalid : freshness.Revision.valid revision = .ok true)
    (hne : text.val ≠ [])
    (hparse : freshness.Revision.parse_token text = .ok (some req))
    (hret : retired = false) (hlag : ¬ revision.epoch < currentEpoch)
    (hsame : req.authority = revision.authority)
    (hnotahead : ¬ req.epoch > revision.epoch)
    (hplace : placeable = true)
    (heqepoch : req.epoch = revision.epoch)
    (hcounter : req.counter > revision.counter) :
    freshness.Source.fence (.Replica revision currentEpoch retired placeable) (some text) =
      .ok (.Err .Unavailable) := by
  have hem : name.Text.is_empty text = .ok false := by rw [textIsEmpty]; simp [hne]
  have heq : name.Text.Insts.CoreCmpPartialEqText.eq req.authority revision.authority =
      .ok true := by
    rw [textEquality]; simp [hsame]
  unfold freshness.Source.fence
  simp only [hvalid, bind_ok, hem, Bool.false_eq_true, ite_false, bind_ok, hparse,
    hret, ite_false, ite_eq_right hlag, heq, ite_true, hnotahead, ite_false,
    hplace, ite_true, heqepoch, ite_true, hcounter]
  split <;> rfl

theorem source_fence_replica_parsed_same_unplaceable
    (revision : freshness.Revision) (currentEpoch : Std.U64) (retired placeable : Bool)
    (text : name.Text) (req : freshness.Revision)
    (hvalid : freshness.Revision.valid revision = .ok true)
    (hne : text.val ≠ [])
    (hparse : freshness.Revision.parse_token text = .ok (some req))
    (hret : retired = false) (hlag : ¬ revision.epoch < currentEpoch)
    (hsame : req.authority = revision.authority)
    (hplace : placeable = false) :
    freshness.Source.fence (.Replica revision currentEpoch retired placeable) (some text) =
      .ok (.Err .Unavailable) := by
  have hem : name.Text.is_empty text = .ok false := by rw [textIsEmpty]; simp [hne]
  have heq : name.Text.Insts.CoreCmpPartialEqText.eq req.authority revision.authority =
      .ok true := by
    rw [textEquality]; simp [hsame]
  by_cases hahead : req.epoch > revision.epoch
  · exact source_fence_replica_parsed_same_epoch_ahead revision currentEpoch retired placeable
      text req hvalid hne hparse hret hlag hsame hahead
  · unfold freshness.Source.fence
    simp only [hvalid, bind_ok, hem, Bool.false_eq_true, ite_false, bind_ok, hparse,
      hret, ite_false, ite_eq_right hlag, heq, ite_true, hahead, ite_false,
      hplace, Bool.false_eq_true, ite_false]

theorem source_fence_replica_parsed_foreign_or_permitted
    (revision : freshness.Revision) (currentEpoch : Std.U64) (retired placeable : Bool)
    (text : name.Text) (req : freshness.Revision)
    (hvalid : freshness.Revision.valid revision = .ok true)
    (hne : text.val ≠ [])
    (hparse : freshness.Revision.parse_token text = .ok (some req))
    (hret : retired = false) (hlag : ¬ revision.epoch < currentEpoch)
    (hallow : req.authority ≠ revision.authority ∨
      (placeable = true ∧ ¬ req.epoch > revision.epoch ∧
        (req.epoch = revision.epoch → req.counter ≤ revision.counter))) :
    freshness.Source.fence (.Replica revision currentEpoch retired placeable) (some text) =
      FenceTokenResult revision := by
  have hem : name.Text.is_empty text = .ok false := by rw [textIsEmpty]; simp [hne]
  unfold freshness.Source.fence
  simp only [hvalid, bind_ok, hem, Bool.false_eq_true, ite_false, bind_ok, hparse,
    hret, ite_false, ite_eq_right hlag]
  -- Branch on authority equality.
  by_cases hsame : req.authority = revision.authority
  · have heq : name.Text.Insts.CoreCmpPartialEqText.eq req.authority revision.authority =
        .ok true := by rw [textEquality]; simp [hsame]
    simp only [heq, ite_true]
    rcases hallow with hneauth | ⟨hplace, hnotahead, hcounter⟩
    · exact (hneauth hsame).elim
    · by_cases hahead : req.epoch > revision.epoch
      · exact False.elim (hnotahead hahead)
      · simp only [hahead, ite_false]
        -- placeable must be true
        cases placeable with
        | false => simp at hplace
        | true =>
          by_cases hepe : req.epoch = revision.epoch
          · have hcle := hcounter hepe
            have hnotgt : ¬ req.counter > revision.counter := by
              have hcle' : req.counter.val ≤ revision.counter.val := hcle
              show ¬ (revision.counter.val < req.counter.val); omega
            simp only [hepe, ite_true, hnotgt, ite_false]
            simp only [ite_true, bind_ok]
            unfold FenceTokenResult
            cases htok : freshness.Revision.token revision with
            | ok o => cases o <;> rfl
            | fail e => rfl
            | exhausted => rfl
          · simp only [hepe, ite_false]
            simp only [ite_true, bind_ok]
            unfold FenceTokenResult
            cases htok : freshness.Revision.token revision with
            | ok o => cases o <;> rfl
            | fail e => rfl
            | exhausted => rfl
  · have heq : name.Text.Insts.CoreCmpPartialEqText.eq req.authority revision.authority =
        .ok false := by rw [textEquality]; simp [hsame]
    simp only [heq, ite_false, Bool.false_eq_true, ite_false]
    cases placeable with
    | true =>
      simp only [ite_true, bind_ok]
      unfold FenceTokenResult
      cases htok : freshness.Revision.token revision with
      | ok o => cases o <;> rfl
      | fail e => rfl
      | exhausted => rfl
    | false =>
      simp only [ite_true, bind_ok]
      unfold FenceTokenResult
      cases htok : freshness.Revision.token revision with
      | ok o => cases o <;> rfl
      | fail e => rfl
      | exhausted => rfl

private theorem fence_token_result_exists (revision : freshness.Revision)
    (hcap : revision.authority.val.length + 37 < UScalarTy.Usize.size) :
    ∃ r : core.result.Result name.Text freshness.FenceError,
      FenceTokenResult revision = .ok r := by
  obtain ⟨o, ho⟩ := revision_token_total revision hcap
  cases o with
  | none =>
    refine ⟨.Err .InvalidSource, ?_⟩
    unfold FenceTokenResult
    rw [ho]
  | some tok =>
    refine ⟨.Ok tok, ?_⟩
    unfold FenceTokenResult
    rw [ho]

theorem source_fence_replica_total (revision : freshness.Revision)
    (currentEpoch : Std.U64) (retired placeable : Bool) (floor : Option name.Text)
    (hcap : revision.authority.val.length + 37 < UScalarTy.Usize.size)
    (hfloorcap : ∀ text, floor = some text → text.val.length + 1 < UScalarTy.Usize.size) :
    ∃ r, freshness.Source.fence (.Replica revision currentEpoch retired placeable) floor = .ok r := by
  have hauth_cap : revision.authority.val.length + 1 < UScalarTy.Usize.size := by omega
  obtain ⟨b, hb⟩ := revision_valid_total revision hauth_cap
  cases b with
  | false =>
    exact ⟨_, source_fence_replica_invalid_revision revision currentEpoch retired placeable floor hb⟩
  | true =>
    have htok_exists := fence_token_result_exists revision hcap
    cases floor with
    | none =>
      by_cases hret : retired = true
      · refine ⟨.Err .Unavailable, ?_⟩
        unfold freshness.Source.fence
        simp [hb, hret]
      · have hrf : retired = false := by cases retired <;> simp_all
        by_cases hlag : revision.epoch < currentEpoch
        · refine ⟨.Err .Unavailable, ?_⟩
          unfold freshness.Source.fence
          simp [hb, hret, hlag]
        · obtain ⟨r, hr⟩ := htok_exists
          refine ⟨r, ?_⟩
          rw [source_fence_replica_no_floor_token_result revision currentEpoch retired placeable
            hb hrf hlag]
          exact hr
    | some text =>
      by_cases hempty : text.val = []
      · have hem : name.Text.is_empty text = .ok true := by rw [textIsEmpty]; simp [hempty]
        by_cases hret : retired = true
        · refine ⟨.Err .Unavailable, ?_⟩
          unfold freshness.Source.fence
          simp [hb, hem, hret]
        · have hrf : retired = false := by cases retired <;> simp_all
          by_cases hlag : revision.epoch < currentEpoch
          · refine ⟨.Err .Unavailable, ?_⟩
            unfold freshness.Source.fence
            simp [hb, hem, hret, hlag]
          · obtain ⟨r, hr⟩ := htok_exists
            refine ⟨r, ?_⟩
            rw [source_fence_replica_empty_floor_token_result revision currentEpoch retired
              placeable text hb hempty hrf hlag]
            exact hr
      · have hne : text.val ≠ [] := hempty
        have hem : name.Text.is_empty text = .ok false := by rw [textIsEmpty]; simp [hne]
        have hfloorcap' := hfloorcap text rfl
        obtain ⟨po, hpo⟩ := revision_parse_token_total text hfloorcap'
        cases po with
        | none =>
          refine ⟨.Err .InvalidFloor, ?_⟩
          unfold freshness.Source.fence
          simp [hb, hem, hpo]
        | some req =>
          by_cases hret : retired = true
          · refine ⟨.Err .Unavailable, ?_⟩
            unfold freshness.Source.fence
            simp [hb, hem, hpo, hret]
          · have hrf : retired = false := by cases retired <;> simp_all
            by_cases hlag : revision.epoch < currentEpoch
            · refine ⟨.Err .Unavailable, ?_⟩
              unfold freshness.Source.fence
              simp [hb, hem, hpo, hret, hlag]
            · by_cases hsame : req.authority = revision.authority
              · have heq : name.Text.Insts.CoreCmpPartialEqText.eq req.authority
                    revision.authority = .ok true := by
                  rw [textEquality]; simp [hsame]
                by_cases hahead : req.epoch > revision.epoch
                · refine ⟨.Err .Unavailable, ?_⟩
                  exact source_fence_replica_parsed_same_epoch_ahead revision currentEpoch
                    retired placeable text req hb hne hpo hrf hlag hsame hahead
                · cases placeable with
                  | false =>
                    refine ⟨.Err .Unavailable, ?_⟩
                    exact source_fence_replica_parsed_same_unplaceable revision currentEpoch
                      retired false text req hb hne hpo hrf hlag hsame rfl
                  | true =>
                    by_cases hepe : req.epoch = revision.epoch
                    · by_cases hc : req.counter > revision.counter
                      · refine ⟨.Err .Unavailable, ?_⟩
                        exact source_fence_replica_parsed_same_placeable_counter_ahead
                          revision currentEpoch retired true text req hb hne hpo hrf hlag
                          hsame hahead rfl hepe hc
                      · obtain ⟨r, hr⟩ := htok_exists
                        refine ⟨r, ?_⟩
                        have hallow : req.authority ≠ revision.authority ∨
                            (true = true ∧ ¬ req.epoch > revision.epoch ∧
                              (req.epoch = revision.epoch →
                                req.counter ≤ revision.counter)) := by
                          right
                          refine ⟨rfl, hahead, ?_⟩
                          intro _
                          have hcval : ¬ (revision.counter.val < req.counter.val) := hc
                          exact Nat.le_of_not_lt hcval
                        rw [source_fence_replica_parsed_foreign_or_permitted revision
                          currentEpoch retired true text req hb hne hpo hrf hlag hallow]
                        exact hr
                    · obtain ⟨r, hr⟩ := htok_exists
                      refine ⟨r, ?_⟩
                      have hallow : req.authority ≠ revision.authority ∨
                          (true = true ∧ ¬ req.epoch > revision.epoch ∧
                            (req.epoch = revision.epoch →
                              req.counter ≤ revision.counter)) := by
                        right
                        refine ⟨rfl, hahead, ?_⟩
                        intro hh; exact (hepe hh).elim
                      rw [source_fence_replica_parsed_foreign_or_permitted revision
                        currentEpoch retired true text req hb hne hpo hrf hlag hallow]
                      exact hr
              · obtain ⟨r, hr⟩ := htok_exists
                refine ⟨r, ?_⟩
                have hallow : req.authority ≠ revision.authority ∨
                    (placeable = true ∧ ¬ req.epoch > revision.epoch ∧
                      (req.epoch = revision.epoch →
                        req.counter ≤ revision.counter)) := Or.inl hsame
                rw [source_fence_replica_parsed_foreign_or_permitted revision
                  currentEpoch retired placeable text req hb hne hpo hrf hlag hallow]
                exact hr

theorem source_fence_total (source : freshness.Source) (floor : Option name.Text)
    (hcap : ∀ (r : freshness.Revision) (ce : Std.U64) (ret pl : Bool),
      source = .Replica r ce ret pl →
        r.authority.val.length + 37 < UScalarTy.Usize.size)
    (hfloorcap : ∀ text, floor = some text → text.val.length + 1 < UScalarTy.Usize.size) :
    ∃ r, freshness.Source.fence source floor = .ok r := by
  cases source with
  | Current token => exact source_fence_current_total token floor
  | Replica revision currentEpoch retired placeable =>
    exact source_fence_replica_total revision currentEpoch retired placeable floor
      (hcap revision currentEpoch retired placeable rfl) hfloorcap

-- ---------------------------------------------------------------------------
-- Restamping, non-repeating tokens and snapshot acceptance.

theorem restamp_none_subject_missing (proof : freshness.SharedProof)
    (session : freshness.SessionStamp)
    (hsubj : session.subject_context = none) :
    freshness.restamp proof session = .ok none := by
  unfold freshness.restamp
  simp only [hsubj]

theorem restamp_none_token_missing (proof : freshness.SharedProof)
    (session : freshness.SessionStamp) (subj : name.Text)
    (hsubj : session.subject_context = some subj)
    (htok : session.snapshot_token = none) :
    freshness.restamp proof session = .ok none := by
  unfold freshness.restamp
  simp only [hsubj, htok]

theorem restamp_total (proof : freshness.SharedProof)
    (session : freshness.SessionStamp) :
    ∃ o, freshness.restamp proof session = .ok o := by
  cases hsubj : session.subject_context with
  | none => exact ⟨none, restamp_none_subject_missing proof session hsubj⟩
  | some subj =>
    cases htok : session.snapshot_token with
    | none => exact ⟨none, restamp_none_token_missing proof session subj hsubj htok⟩
    | some tok =>
      by_cases hse : subj.val = []
      · refine ⟨none, ?_⟩
        exact FreshnessLaws.restamp_none_subject_empty proof session subj hsubj hse
      · by_cases hte : tok.val = []
        · refine ⟨none, ?_⟩
          exact FreshnessLaws.restamp_none_token_empty proof session subj tok hsubj htok
            hse hte
        · have hee : (FreshnessLaws.chooseEtagSpec session.descriptor_etag
              proof.descriptor_etag).val = [] ∨
              (FreshnessLaws.chooseEtagSpec session.descriptor_etag
                proof.descriptor_etag).val ≠ [] := by
            by_cases h : (FreshnessLaws.chooseEtagSpec session.descriptor_etag
                proof.descriptor_etag).val = []
            · exact Or.inl h
            · exact Or.inr h
          rcases hee with hee | hene
          · refine ⟨none, ?_⟩
            exact FreshnessLaws.restamp_none_etag_empty proof session subj tok hsubj htok
              hse hte hee
          · cases hps : proof.snapshot_token with
            | none =>
              obtain ⟨exp, hexp, _⟩ := Freshness.earlier_total proof.proof_expiry
                session.session_expiry
              refine ⟨some (subj, tok, FreshnessLaws.chooseEtagSpec
                session.descriptor_etag proof.descriptor_etag, exp), ?_⟩
              exact FreshnessLaws.restamp_success proof session subj tok
                (FreshnessLaws.chooseEtagSpec session.descriptor_etag proof.descriptor_etag)
                exp hsubj htok hse hte rfl hene
                (by simpa [hps] using FreshnessLaws.is_empty_opt_text_none) hexp
            | some ptok =>
              by_cases hpe : ptok.val = []
              · refine ⟨none, ?_⟩
                exact FreshnessLaws.restamp_none_proof_token_empty proof session subj tok
                  ptok hsubj htok hse hte hene hps hpe
              · obtain ⟨exp, hexp, _⟩ := Freshness.earlier_total proof.proof_expiry
                  session.session_expiry
                refine ⟨some (subj, tok, FreshnessLaws.chooseEtagSpec
                  session.descriptor_etag proof.descriptor_etag, exp), ?_⟩
                have hpfalse : freshness.is_empty_opt_text proof.snapshot_token = .ok false := by
                  rw [hps]
                  simp [freshness.is_empty_opt_text, textIsEmpty, hpe]
                exact FreshnessLaws.restamp_success proof session subj tok
                  (FreshnessLaws.chooseEtagSpec session.descriptor_etag
                    proof.descriptor_etag) exp hsubj htok hse hte rfl hene hpfalse hexp

theorem restamp_total_unconditional (proof : freshness.SharedProof)
    (session : freshness.SessionStamp) :
    ∃ o, freshness.restamp proof session = .ok o :=
  restamp_total proof session

theorem non_repeating_exact_total (seen : Slice name.Text) (candidate : name.Text) :
    ∃ b, freshness.non_repeating seen candidate = .ok b ∧
      (b = true ↔ candidate.val ≠ [] ∧ ∀ x ∈ seen.val, x ≠ candidate) :=
  FreshnessLaws.non_repeating_exact seen candidate

theorem accept_snapshot_total (floor : Option name.Text) (source : freshness.Source)
    (sent : name.Text)
    (hcap : ∀ (r : freshness.Revision) (ce : Std.U64) (ret pl : Bool),
      source = .Replica r ce ret pl →
        r.authority.val.length + 37 < UScalarTy.Usize.size)
    (hfloorcap : ∀ text, floor = some text → text.val.length + 1 < UScalarTy.Usize.size) :
    ∃ b, freshness.accept_snapshot floor source sent = .ok b := by
  obtain ⟨r, hr⟩ := source_fence_total source floor hcap hfloorcap
  rw [FreshnessLaws.accept_snapshot_eval, hr]
  cases r with
  | Ok token =>
    exact ⟨_, textEquality sent token⟩
  | Err e => exact ⟨false, rfl⟩

theorem accept_snapshot_exact (floor : Option name.Text) (source : freshness.Source)
    (sent : name.Text)
    (hcap : ∀ (r : freshness.Revision) (ce : Std.U64) (ret pl : Bool),
      source = .Replica r ce ret pl →
        r.authority.val.length + 37 < UScalarTy.Usize.size)
    (hfloorcap : ∀ text, floor = some text → text.val.length + 1 < UScalarTy.Usize.size) :
    ∃ b, freshness.accept_snapshot floor source sent = .ok b ∧
      (b = true ↔ ∃ token : name.Text,
        freshness.Source.fence source floor = .ok (.Ok token) ∧ sent = token) := by
  obtain ⟨r, hr⟩ := source_fence_total source floor hcap hfloorcap
  cases r with
  | Ok token =>
    refine ⟨decide (sent = token),
      FreshnessLaws.accept_snapshot_ok_iff floor source sent token hr, ?_⟩
    constructor
    · intro h
      exact ⟨token, hr, of_decide_eq_true h⟩
    · rintro ⟨tok, htok, hsent⟩
      have htok' : core.result.Result.Ok token = core.result.Result.Ok tok :=
        Result.ok.inj (hr.symm.trans htok)
      have heq : token = tok := core.result.Result.Ok.inj htok'
      rw [hsent, heq]
      simp
  | Err e =>
    refine ⟨false, FreshnessLaws.accept_snapshot_refused floor source sent e hr, ?_⟩
    constructor
    · intro h; cases h
    · rintro ⟨token, htoken, _⟩
      have hbad : core.result.Result.Err e = core.result.Result.Ok token :=
        Result.ok.inj (hr.symm.trans htoken)
      cases hbad

theorem accept_snapshot_matches_fence (floor : Option name.Text)
    (source : freshness.Source) (sent : name.Text) (token : name.Text)
    (h : freshness.Source.fence source floor = .ok (.Ok token)) :
    freshness.accept_snapshot floor source sent = .ok (decide (sent = token)) :=
  FreshnessLaws.accept_snapshot_ok_iff floor source sent token h

theorem accept_snapshot_refused_fence (floor : Option name.Text)
    (source : freshness.Source) (sent : name.Text)
    (error : freshness.FenceError)
    (h : freshness.Source.fence source floor = .ok (.Err error)) :
    freshness.accept_snapshot floor source sent = .ok false :=
  FreshnessLaws.accept_snapshot_refused floor source sent error h

-- ---------------------------------------------------------------------------
-- Timestamp millis on arbitrary translated structures.

theorem timestamp_millis_partial_exact (t : freshness.Timestamp) :
    freshness.Timestamp.millis t ≠ .exhausted ∧
    (∀ ms : Std.I64, freshness.Timestamp.millis t = .ok ms →
      ms.val = t.seconds.val * 1000 + (t.nanos.val / 1000000 : Nat)) ∧
    (∀ e : Error, freshness.Timestamp.millis t = .fail e → e = .integerOverflow) := by
  let frac : Std.U32 := ⟨t.nanos.val / 1000000,
    Nat.lt_of_le_of_lt (Nat.div_le_self ..) t.nanos.bound⟩
  have hdiv : t.nanos / (⟨1000000, by decide⟩ : Std.U32) = Result.ok frac := by
    apply UScalar.div_of_ne_zero
    decide
  have hwidened : (UScalar.hcast .I64 frac).val =
      ((t.nanos.val / 1000000 : Nat) : Int) := by
    apply UScalar.hcast_val_of_bits_lt
    decide
  have hbase : freshness.Timestamp.millis t =
      ((t.seconds * (⟨1000, by decide⟩ : Std.I64)) >>= fun p =>
        p + UScalar.hcast .I64 frac) := by
    unfold freshness.Timestamp.millis
    simp only [hdiv, bind_ok, lift]
  have hmul_ne : t.seconds * (⟨1000, by decide⟩ : Std.I64) ≠ Result.exhausted :=
    (IScalar.operations_ne_exhausted t.seconds (⟨1000, by decide⟩ : Std.I64)).2.2.1
  have hadd_ne : ∀ p : Std.I64,
      p + UScalar.hcast .I64 frac ≠ Result.exhausted := fun p =>
    (IScalar.operations_ne_exhausted p (UScalar.hcast .I64 frac)).1
  refine ⟨?_, ?_, ?_⟩
  · rw [hbase]
    cases hm : t.seconds * (⟨1000, by decide⟩ : Std.I64) with
    | ok p => simp only [hm, bind_ok]; exact hadd_ne p
    | fail e => simp only [hm, bind_fail]; intro h; cases h
    | exhausted => exact False.elim (hmul_ne hm)
  · intro ms hms
    rw [hbase] at hms
    cases hm : t.seconds * (⟨1000, by decide⟩ : Std.I64) with
    | fail e => simp only [hm, bind_fail] at hms; cases hms
    | exhausted => exact False.elim (hmul_ne hm)
    | ok p =>
      have hp : p.val = t.seconds.val * 1000 := IScalar.mul_eq_ok_iff.mp hm
      simp only [hm, bind_ok] at hms
      cases ha : p + UScalar.hcast .I64 frac with
      | fail e => simp only [ha] at hms; cases hms
      | exhausted => exact False.elim (hadd_ne p ha)
      | ok out =>
        simp only [ha, Result.ok.injEq] at hms
        have hout : out = ms := hms
        subst hout
        have hadd : out.val = p.val + (UScalar.hcast .I64 frac).val :=
          IScalar.add_eq_ok_iff.mp ha
        rw [hadd, hp, hwidened]
  · intro e he
    rw [hbase] at he
    cases hm : t.seconds * (⟨1000, by decide⟩ : Std.I64) with
    | ok p =>
      simp only [hm, bind_ok] at he
      cases ha : p + UScalar.hcast .I64 frac with
      | ok ms => simp only [ha] at he; cases he
      | fail e0 =>
        simp only [ha, Result.fail.injEq] at he
        have hfail := (IScalar.add_eq_fail_iff.mp ha).2
        exact he.symm.trans hfail
      | exhausted => exact False.elim (hadd_ne p ha)
    | fail e0 =>
      simp only [hm, bind_fail, Result.fail.injEq] at he
      have hfail := (IScalar.mul_eq_fail_iff.mp hm).2
      exact he.symm.trans hfail
    | exhausted => exact False.elim (hmul_ne hm)

theorem timestamp_millis_exhausted_impossible (t : freshness.Timestamp) :
    freshness.Timestamp.millis t ≠ .exhausted :=
  (timestamp_millis_partial_exact t).1

theorem decimal_component_exact (bytes : Slice Std.U8) (o : Option Std.U64) :
    freshness.decimal_component bytes = .ok o ↔
      (o = none ∧ ¬ CanonicalDecimalBytes bytes.val) ∨
      (∃ v, o = some v ∧ CanonicalDecimalBytes bytes.val ∧
        v.val = DigitValue bytes.val) := by
  by_cases hcan : CanonicalDecimalBytes bytes.val
  · obtain ⟨v0, heq, hv0⟩ := (decimal_component_canonical bytes).1 hcan
    rw [heq]
    constructor
    · intro h
      have ho : some v0 = o := Result.ok.inj h
      subst ho
      exact Or.inr ⟨v0, rfl, hcan, hv0⟩
    · rintro (⟨hno, hnc⟩ | ⟨v, hv, _, hvv⟩)
      · exact False.elim (hnc hcan)
      · rw [hv]
        congr 1
        rw [Option.some.injEq]
        apply UScalar.val_inj
        exact hv0.trans hvv.symm
  · have heq := (decimal_component_canonical bytes).2 hcan
    rw [heq]
    constructor
    · intro h
      have ho : none = o := Result.ok.inj h
      subst ho
      exact Or.inl ⟨rfl, hcan⟩
    · rintro (⟨rfl, _⟩ | ⟨v, hv, hc, _⟩)
      · rfl
      · exact (hcan hc).elim

theorem revision_token_exact (r : freshness.Revision)
    (hcap : r.authority.val.length + 37 < UScalarTy.Usize.size)
    (o : Option name.Text) :
    freshness.Revision.token r = .ok o ↔
      (freshness.Revision.valid r = .ok false ∧ o = none) ∨
      (freshness.Revision.valid r = .ok true ∧
        ((Utf8Valid (TokenBytes r) ∧
            ∃ t : name.Text, o = some t ∧ t.val = TokenBytes r) ∨
          (¬ Utf8Valid (TokenBytes r) ∧ o = none))) := by
  have hauth_cap : r.authority.val.length + 1 < UScalarTy.Usize.size := by omega
  obtain ⟨b, hb⟩ := revision_valid_total r hauth_cap
  cases b with
  | false =>
    rw [revision_token_invalid r hb]
    constructor
    · intro h
      have ho : none = o := Result.ok.inj h
      subst ho
      exact Or.inl ⟨hb, rfl⟩
    · rintro (⟨_, rfl⟩ | ⟨hbad, _⟩)
      · rfl
      · rw [hb] at hbad; cases hbad
  | true =>
    rw [revision_token_valid_true_exact r hcap hb o]
    constructor
    · intro h; exact Or.inr ⟨hb, h⟩
    · rintro (⟨hbad, _⟩ | ⟨_, h⟩)
      · rw [hb] at hbad; cases hbad
      · exact h

theorem source_fence_replica_empty_or_none_unavailable
    (revision : freshness.Revision) (currentEpoch : Std.U64)
    (retired placeable : Bool) (floor : Option name.Text)
    (hvalid : freshness.Revision.valid revision = .ok true)
    (hfloor : floor = none ∨ ∃ text, floor = some text ∧ text.val = [])
    (havail : retired = true ∨ revision.epoch < currentEpoch) :
    freshness.Source.fence (.Replica revision currentEpoch retired placeable) floor =
      .ok (.Err .Unavailable) := by
  rcases hfloor with rfl | ⟨text, rfl, hempty⟩
  · unfold freshness.Source.fence
    simp only [hvalid, bind_ok]
    rcases havail with hret | hlag
    · simp [hret]
    · by_cases hret : retired = true
      · simp [hret]
      · have hrf : retired = false := by cases retired <;> simp_all
        simp [hrf, hlag]
  · have hem : name.Text.is_empty text = .ok true := by rw [textIsEmpty]; simp [hempty]
    unfold freshness.Source.fence
    simp only [hvalid, bind_ok, hem, ite_true]
    rcases havail with hret | hlag
    · simp [hret]
    · by_cases hret : retired = true
      · simp [hret]
      · have hrf : retired = false := by cases retired <;> simp_all
        simp [hrf, hlag]

-- ---------------------------------------------------------------------------
-- Closed kernel reductions for the new codec and boundary cases.

section Reductions
private def txt (bytes : List Nat) (fits : bytes.length < UScalarTy.Usize.size := by decide)
    (byteRange : ∀ x ∈ bytes, x < 256 := by decide) : name.Text :=
  (Str.ofBytes bytes fits byteRange).bytes

private def revA12 : freshness.Revision :=
  ⟨txt [97], ⟨1, by decide⟩, ⟨2, by decide⟩⟩
private def tokA12 : name.Text := txt [118, 49, 58, 97, 58, 49, 58, 50] -- v1:a:1:2
private def slashBytes : Slice Std.U8 := txt [97, 58, 98]

private theorem decimal_component_reduce :
    freshness.decimal_component (txt [49, 50]) = .ok (some ⟨12, by decide⟩) := rfl

private theorem decimal_component_leading_zero_reduce :
    freshness.decimal_component (txt [48, 49]) = .ok none := rfl

private theorem decimal_bytes_reduce :
    freshness.decimal_bytes (⟨123, by decide⟩ : Std.U64) =
      .ok (⟨[⟨49, by decide⟩, ⟨50, by decide⟩, ⟨51, by decide⟩], by decide⟩ :
        alloc.vec.Vec Std.U8) := rfl

private theorem forbidden_truncated_two_reduce :
    freshness.is_forbidden_authority_at (txt [194]) (⟨0, by decide⟩ : Std.Usize) =
      .ok false := rfl

private theorem forbidden_two_byte_nbsp_reduce :
    freshness.is_forbidden_authority_at (txt [194, 160]) (⟨0, by decide⟩ : Std.Usize) =
      .ok true := rfl

private theorem forbidden_three_byte_line_separator_reduce :
    freshness.is_forbidden_authority_at (txt [226, 128, 168])
      (⟨0, by decide⟩ : Std.Usize) = .ok true := rfl

private theorem revision_token_reduce :
    freshness.Revision.token revA12 = .ok (some tokA12) := rfl

private theorem revision_token_invalid_reduce :
    freshness.Revision.token ⟨txt [], ⟨1, by decide⟩, ⟨0, by decide⟩⟩ = .ok none := rfl

#reduce freshness.decimal_component (txt [49, 50])
#reduce freshness.Revision.token revA12
#reduce freshness.Source.fence (.Replica revA12 ⟨1, by decide⟩ false true) none

#print axioms decimal_component_reduce
#print axioms decimal_bytes_reduce
#print axioms forbidden_three_byte_line_separator_reduce
#print axioms revision_token_reduce

private theorem revision_parse_token_roundtrip_reduce :
    freshness.Revision.parse_token tokA12 = .ok (some revA12) := rfl

private theorem revision_parse_token_zero_epoch_reduce :
    freshness.Revision.parse_token (txt [118, 49, 58, 97, 58, 48, 58, 48]) = .ok none := rfl

private theorem subslice_reduce :
    freshness.subslice (txt [97, 58, 98]) (⟨1, by decide⟩ : Std.Usize)
      (⟨2, by decide⟩ : Std.Usize) =
      .ok (txt [58]) := rfl

#reduce freshness.Revision.parse_token tokA12
#print axioms revision_parse_token_roundtrip_reduce
end Reductions
end AuthzProof.FreshnessComplete




