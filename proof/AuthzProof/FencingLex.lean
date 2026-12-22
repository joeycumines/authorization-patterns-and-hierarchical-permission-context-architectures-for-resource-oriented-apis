module
public import AuthzProof.Text
public import AuthzProof.Scan

/-! Byte-level authority and decimal contracts for the reference revision codec. -/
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

private theorem to_len_lt (i : Std.Usize) (s : Slice α) : i < s.len ↔ i.val < s.val.length := by
  change i.val < s.len.val ↔ _
  rw [Slice.len_val]

private theorem from_len_le (i : Std.Usize) (s : Slice α) : s.len ≤ i ↔ s.val.length ≤ i.val := by
  change s.len.val ≤ i.val ↔ _
  rw [Slice.len_val]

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
    have hlt1 : i1 < bytes.len := (to_len_lt ..).mpr hi1
    have hnot2 : ¬ (bytes.len ≤ i2) := by
      rw [from_len_le]; omega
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
      have hlt1 : i1 < bytes.len := (to_len_lt ..).mpr h1lt
      have hge2 : bytes.len ≤ i2 := by
        rw [from_len_le]
        exact Nat.le_of_not_gt h2lt
      have hb1 : byteVal? bytes.val (i.val + 1) = some (bytes.val[i1.val]'h1lt).val := by
        change byteVal? bytes.val i1.val = _
        exact byteVal?_getElem bytes.val i1.val h1lt
      have hb2none : byteVal? bytes.val (i.val + 2) = none := by
        change byteVal? bytes.val i2.val = none
        exact byteVal?_none bytes.val i2.val ((from_len_le ..).mp hge2)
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
        rw [to_len_lt]; exact h1lt
      have hge2 : bytes.len ≤ i2 := by
        rw [from_len_le]
        exact Nat.le_of_not_gt h2lt
      have hb1none : byteVal? bytes.val (i.val + 1) = none := by
        change byteVal? bytes.val i1.val = none
        exact byteVal?_none bytes.val i1.val (Nat.le_of_not_gt h1lt)
      have hb2none : byteVal? bytes.val (i.val + 2) = none := by
        change byteVal? bytes.val i2.val = none
        exact byteVal?_none bytes.val i2.val ((from_len_le ..).mp hge2)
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
      rw [to_len_lt]; omega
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
    have hcond : i < Slice.len bytes := (to_len_lt ..).mpr hpos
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
      rw [to_len_lt]; omega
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
    have hcond : i < Slice.len bytes := (to_len_lt ..).mpr hpos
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
      change ¬ (⟨16, by decide⟩ : Std.Usize) < bytes.len
      rw [to_len_lt]
      exact Nat.not_lt_of_ge hlen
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
        exact (to_len_lt ..).mp hmore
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
        have hnm : ¬ (bytes.val.length > 1) := mt (to_len_lt ⟨1, by decide⟩ bytes).mpr hmore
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
          have hnm : ¬ (bytes.val.length > 16) := mt (to_len_lt ⟨16, by decide⟩ bytes).mpr hgt16
          omega
        have hloop0 := decimal_loop0_if bytes hlen
        have hloop1 := decimal_component_loop1_eq bytes (⟨0, by decide⟩ : Std.U64)
          (⟨0, by decide⟩ : Std.Usize)
        by_cases hmore : Slice.len bytes > (⟨1, by decide⟩ : Std.Usize)
        · have hmoreNat : 1 < bytes.val.length := by
            exact (to_len_lt ..).mp hmore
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
              have hnm : ¬ (bytes.val.length > 1) := mt (to_len_lt ⟨1, by decide⟩ bytes).mpr hmore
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

theorem decDigits_zero : DecDigits 0 = [] := by
  rw [DecDigits]; simp

theorem decDigits_pos {v : Nat} (hv : v ≠ 0) :
    DecDigits v = DecDigits (v / 10) ++ [digitByteFromMod v] := by
  rw [DecDigits]
  simp [hv]

theorem decimalBytesSpec_pos {v : Nat} (hv : v ≠ 0) :
    DecimalBytesSpec v = DecDigits v := by
  unfold DecimalBytesSpec
  simp [hv]

theorem decimalBytesSpec_zero : DecimalBytesSpec 0 = [⟨48, by decide⟩] := by
  unfold DecimalBytesSpec; simp

theorem decDigits_length_le (v : Nat) : ∀ k : Nat, v < 10 ^ k →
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

theorem decimalBytesSpec_length (v : Std.U64) :
    (DecimalBytesSpec v.val).length ≤ 20 := by
  by_cases hv : v.val = 0
  · rw [hv, decimalBytesSpec_zero]; simp
  · rw [decimalBytesSpec_pos hv]
    exact decDigits_length_le20 v

theorem split_at_exact {α : Type} (xs : Slice α) (i : Std.Usize)
    (h : i.val ≤ xs.val.length) :
    core.slice.Slice.split_at xs i =
      .ok (⟨xs.val.take i.val, by
              rw [List.length_take]
              exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) xs.bound⟩,
           ⟨xs.val.drop i.val, by
              rw [List.length_drop]
              exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) xs.bound⟩) := by
  unfold core.slice.Slice.split_at
  rw [dite_eq_left (by simpa using h)]
  exact congrArg Result.ok (Prod.ext (Slice.val_inj rfl) (Slice.val_inj (suffix_eq_drop _ _)))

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
  have len : b.len = (⟨2, by decide⟩ : Std.Usize) ↔ b.val.length = 2 :=
    ⟨fun e => by simpa using congrArg UScalar.val e, fun e => UScalar.val_inj (by simpa using e)⟩
  by_cases size : b.val.length = 2
  · have first := Slice.index_usize_of_lt b ⟨0, by decide⟩ (show 0 < b.val.length by omega)
    have second := Slice.index_usize_of_lt b ⟨1, by decide⟩ (show 1 < b.val.length by omega)
    simp only [freshness.is_v1_bytes, len.mpr size, bne_self_eq_false, Bool.false_eq_true, ite_false,
      first, second, bind_ok]
    have spelling : b.val = [u8 118, u8 49] ↔
        b.val[0]'(by omega) = u8 118 ∧ b.val[1]'(by omega) = u8 49 :=
      (Iff.intro
        (fun h => List.cons.inj ((List.eq_getElem_of_length_eq_two b.val size).symm.trans h) |>
          fun ⟨x, y⟩ => ⟨x, (List.cons.inj y).1⟩)
        (fun ⟨x,y⟩ => (List.eq_getElem_of_length_eq_two b.val size).trans (by rw [x,y])))
    by_cases head : b.val[0]'(by omega) = u8 118 <;> simp [spelling, head]
  · have spelling : b.val ≠ [u8 118, u8 49] := fun e => size (congrArg List.length e)
    simp [freshness.is_v1_bytes, bne_iff_ne.mpr (mt len.mp size), spelling]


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

#print axioms authority_valid_exact
#print axioms decimal_component_exact
#print axioms subslice_exact
end AuthzProof.FreshnessComplete
