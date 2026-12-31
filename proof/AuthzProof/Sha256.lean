module
public import AuthzProof.Prefix
public import AuthzProof.Utf8

/-! SHA-256 as FIPS 180-4 defines it (§§4.1.2, 4.2.2, 5.1.1, 5.3.3, 6.2),
    and the translated digest computes it.

    The standard works on 32-bit words. The Rust keeps a word in a `u64` and
    rotates by multiplying, so that no sum overflows. `low` is the word that
    such a number stands for. -/

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.Sha256

abbrev Word := BitVec 32
abbrev Bytes := List Std.U8

/-! ## The standard -/

def ch (x y z : Word) : Word := (x &&& y) ^^^ (~~~x &&& z)
def maj (x y z : Word) : Word := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)
def Big0 (x : Word) : Word := x.rotateRight 2 ^^^ x.rotateRight 13 ^^^ x.rotateRight 22
def Big1 (x : Word) : Word := x.rotateRight 6 ^^^ x.rotateRight 11 ^^^ x.rotateRight 25
def Small0 (x : Word) : Word := x.rotateRight 7 ^^^ x.rotateRight 18 ^^^ x >>> 3
def Small1 (x : Word) : Word := x.rotateRight 17 ^^^ x.rotateRight 19 ^^^ x >>> 10

/-- The first 64 primes. -/
def primes : List Nat :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131,
   137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271,
   277, 281, 283, 293, 307, 311]

/-- The constants `K`. -/
def constants : List Nat := server.digest.ROUND.val.map UScalar.val

def K (t : Nat) : Word := BitVec.ofNat 32 (constants.getD t 0)

/-- The eight working variables. -/
@[ext] structure Hash where
  (a b c d e f g h : Word)

/-- The initial hash value. -/
def initial : Hash :=
  ⟨0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19⟩

/-- The message schedule of a block. -/
def W (M : Nat → Word) (t : Nat) : Word :=
  if t < 16 then M t else Small1 (W M (t - 2)) + W M (t - 7) + Small0 (W M (t - 15)) + W M (t - 16)

def step (k w : Word) (s : Hash) : Hash :=
  let t1 := s.h + Big1 s.e + ch s.e s.f s.g + k + w
  let t2 := Big0 s.a + maj s.a s.b s.c
  ⟨t1 + t2, s.a, s.b, s.c, s.d + t1, s.e, s.f, s.g⟩

def rounds (M : Nat → Word) : Nat → Hash → Hash
  | 0, s => s
  | t + 1, s => step (K t) (W M t) (rounds M t s)

def compress (H : Hash) (M : Nat → Word) : Hash :=
  let s := rounds M 64 H
  ⟨H.a + s.a, H.b + s.b, H.c + s.c, H.d + s.d, H.e + s.e, H.f + s.f, H.g + s.g, H.h + s.h⟩

/-- `n` in `count` digits, most significant first. -/
def digits (base count n : Nat) : List Nat := (List.range count).map fun i => n / base ^ (count - 1 - i) % base

/-- The word at byte `i`, most significant byte first. -/
def wordAt (m : List Nat) (i : Nat) : Word :=
  BitVec.ofNat 32 (m.getD i 0 * 0x1000000 + m.getD (i + 1) 0 * 0x10000 + m.getD (i + 2) 0 * 0x100 + m.getD (i + 3) 0)

/-- One bit, then zeros up to 64 bits short of a whole block, then the length in bits. -/
def pad (m : List Nat) : List Nat :=
  m ++ 0x80 :: List.replicate ((119 - m.length % 64) % 64) 0 ++ digits 256 8 (8 * m.length)

def block (m : List Nat) (i : Nat) (t : Nat) : Word := wordAt m (64 * i + 4 * t)

def hash (m : List Nat) : Hash :=
  (List.range ((pad m).length / 64)).foldl (fun H i => compress H (block (pad m) i)) initial

def Hash.words (H : Hash) : List Word := [H.a, H.b, H.c, H.d, H.e, H.f, H.g, H.h]

/-- The ASCII of a hexadecimal digit. -/
def hexDigit (d : Nat) : Nat := if d < 10 then 48 + d else 87 + d

def hex (w : Word) : List Nat := (digits 16 8 w.toNat).map hexDigit

/-- The digest in lower-case hexadecimal, between double quotes. -/
def quoted (m : List Nat) : List Nat := 34 :: ((hash m).words.flatMap hex ++ [34])

/-! The constants are what §4.2.2 and §5.3.3 say they are: the first 32 bits of the fractional parts of the cube roots
    of the first 64 primes, and of the square roots of the first eight. -/

theorem primes_first : (List.range 312).filter (fun n => 2 ≤ n ∧ ∀ d ∈ List.range n, 2 ≤ d → n % d ≠ 0) = primes := by decide +kernel

theorem cube_roots : constants.length = primes.length ∧ ∀ x ∈ primes.zip constants, ∃ n ∈ List.range 8,
    (n * 2 ^ 32 + x.2) ^ 3 ≤ x.1 * 2 ^ 96 ∧ x.1 * 2 ^ 96 < (n * 2 ^ 32 + x.2 + 1) ^ 3 := by
  decide +kernel

theorem square_roots : ∀ x ∈ (primes.take 8).zip initial.words, ∃ n ∈ List.range 8,
    (n * 2 ^ 32 + x.2.toNat) ^ 2 ≤ x.1 * 2 ^ 64 ∧ x.1 * 2 ^ 64 < (n * 2 ^ 32 + x.2.toNat + 1) ^ 2 := by
  decide +kernel

/-! ## Words in a `u64` -/

/-- The word that a number stands for. -/
def low (n : Nat) : Word := BitVec.ofNat 32 n

theorem low_add (m n : Nat) : low (m + n) = low m + low n := BitVec.ofNat_add ..

theorem low_mod (n : Nat) : low (n % 4294967296) = low n := by
  apply BitVec.eq_of_toNat_eq; simp [low]

theorem low_xor (m n : Nat) : low (m ^^^ n) = low m ^^^ low n := by
  apply BitVec.eq_of_toNat_eq
  simp only [low, BitVec.toNat_xor, BitVec.toNat_ofNat]
  exact Nat.xor_mod_two_pow

theorem low_and (m n : Nat) : low (m &&& n) = low m &&& low n := by
  apply BitVec.eq_of_toNat_eq
  simp only [low, BitVec.toNat_and, BitVec.toNat_ofNat]
  exact Nat.and_mod_two_pow

theorem low_toNat (w : Word) : low w.toNat = w := BitVec.ofNat_toNat ..

theorem low_div (w : Word) (k : Nat) : low (w.toNat / 2 ^ k) = w >>> k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [low, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, Nat.testBit_div_two_pow, BitVec.getLsbD_ushiftRight]
  rw [Nat.add_comm]; rfl

/-- A word written twice over, shifted right, ends in the word rotated right. -/
theorem low_twice (w : Word) (k : Nat) (small : k < 32) : low (w.toNat * 4294967297 / 2 ^ k) = w.rotateRight k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have split : w.toNat * 4294967297 = 2 ^ 32 * w.toNat + w.toNat := by omega
  simp only [low, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, Nat.testBit_div_two_pow, split,
    Nat.testBit_two_pow_mul_add _ w.isLt, BitVec.getLsbD_rotateRight, Nat.mod_eq_of_lt small]
  by_cases h : i < 32 - k
  · rw [ite_eq_left (show i + k < 32 by omega), ite_eq_left h, Nat.add_comm]; rfl
  · rw [ite_eq_right (show ¬ i + k < 32 by omega), ite_eq_right h]
    rw [show i + k - 32 = i - (32 - k) by omega]; rfl

/-- `x` holds the word `w`. -/
def Fits (x : Std.U64) (w : Word) : Prop := x.val = w.toNat

theorem Fits.lt {x w} (h : Fits x w) : x.val < 4294967296 := h ▸ w.isLt
theorem Fits.low {x w} (h : Fits x w) : low x.val = w := h ▸ low_toNat w

theorem fits_of {x : Std.U64} {w : Word} (lt : x.val < 4294967296) (eq : low x.val = w) : Fits x w := by
  subst eq
  simp only [Fits, Sha256.low, BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt lt).symm

theorem size64 : UScalarTy.U64.size = 18446744073709551616 := by decide

private theorem mixes {x : Std.U64} {w : Word} (h : Fits x w) (p q : Nat) (hp : 2 ≤ p ∧ p < 32) (hq : 2 ≤ q ∧ q < 32) (P Q : Std.U64) (eP : P.val = 2 ^ p) (eQ : Q.val = 2 ^ q) :
    ∃ y a b : Std.U64, x * server.digest.TWICE = Result.ok y ∧ y.val = w.toNat * 4294967297 ∧ y / P = Result.ok a ∧ y / Q = Result.ok b ∧
      (a ^^^ b).val < 4611686018427387904 ∧ low (a ^^^ b).val = w.rotateRight p ^^^ w.rotateRight q := by
  have small := h.lt
  have two : server.digest.TWICE.val = 4294967297 := rfl
  have posP : P.val ≠ 0 := by rw [eP]; exact Nat.ne_of_gt (Nat.two_pow_pos p)
  have posQ : Q.val ≠ 0 := by rw [eQ]; exact Nat.ne_of_gt (Nat.two_pow_pos q)
  have cap := size64
  let y : Std.U64 := ⟨x.val * server.digest.TWICE.val, by rw [two, size64]; omega⟩
  have wide : y.val < 18446744073709551616 := by rw [← size64]; exact y.bound
  have under (r : Nat) (hr : 2 ≤ r) : y.val / 2 ^ r < 2 ^ 62 := by
    refine Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le wide ?_)
    have := Nat.mul_le_mul_right (2 ^ 62) (Nat.pow_le_pow_right (n := 2) (by decide) hr)
    simpa using this
  refine ⟨y, ⟨y.val / P.val, Nat.lt_of_le_of_lt (Nat.div_le_self ..) y.bound⟩, ⟨y.val / Q.val, Nat.lt_of_le_of_lt (Nat.div_le_self ..) y.bound⟩,
    UScalar.mul_eq_ok_iff.mpr rfl, by change x.val * _ = _; rw [two, h], UScalar.div_of_ne_zero _ _ posP, UScalar.div_of_ne_zero _ _ posQ, ?_, ?_⟩
  · simp only [UScalar.xor_val, eP, eQ]
    exact Nat.xor_lt_two_pow (n := 62) (under p hp.1) (under q hq.1)
  · simp only [UScalar.xor_val, eP, eQ, low_xor]
    have : y.val = w.toNat * 4294967297 := by change x.val * _ = _; rw [two, h]
    rw [this, low_twice w p hp.2, low_twice w q hq.2]

/-- A mixing function gives a number below 2^62 that stands for the right word. -/
def Mixes (r : Result Std.U64) (w : Word) : Prop := ∃ y : Std.U64, r = .ok y ∧ y.val < 4611686018427387904 ∧ low y.val = w

theorem small0 {x : Std.U64} {w : Word} (h : Fits x w) : Mixes (server.digest.small0 x) (Small0 w) := by
  obtain ⟨y, a, b, double, _, first, second, under, eq⟩ := mixes h 7 18 (by decide) (by decide) ⟨128, by decide⟩ ⟨262144, by decide⟩ rfl rfl
  have third : x / (⟨8, by decide⟩ : Std.U64) = Result.ok ⟨x.val / 8, Nat.lt_of_le_of_lt (Nat.div_le_self ..) x.bound⟩ := UScalar.div_of_ne_zero _ _ (by decide)
  refine ⟨_, by simp only [server.digest.small0, double, first, second, third, bind_ok, lift]; rfl, ?_, ?_⟩
  · rw [UScalar.xor_val]; exact Nat.xor_lt_two_pow (n := 62) under (by have := h.lt; change x.val / 8 < 4611686018427387904; omega)
  · rw [UScalar.xor_val, low_xor, eq]
    change _ ^^^ low (x.val / 2 ^ 3) = _
    rw [h, low_div]; rfl

theorem small1 {x : Std.U64} {w : Word} (h : Fits x w) : Mixes (server.digest.small1 x) (Small1 w) := by
  obtain ⟨y, a, b, double, _, first, second, under, eq⟩ := mixes h 17 19 (by decide) (by decide) ⟨131072, by decide⟩ ⟨524288, by decide⟩ rfl rfl
  have third : x / (⟨1024, by decide⟩ : Std.U64) = Result.ok ⟨x.val / 1024, Nat.lt_of_le_of_lt (Nat.div_le_self ..) x.bound⟩ := UScalar.div_of_ne_zero _ _ (by decide)
  refine ⟨_, by simp only [server.digest.small1, double, first, second, third, bind_ok, lift]; rfl, ?_, ?_⟩
  · rw [UScalar.xor_val]; exact Nat.xor_lt_two_pow (n := 62) under (by have := h.lt; change x.val / 1024 < 4611686018427387904; omega)
  · rw [UScalar.xor_val, low_xor, eq]
    change _ ^^^ low (x.val / 2 ^ 10) = _
    rw [h, low_div]; rfl

private theorem rotates {w : Word} (r : Nat) (hr : 2 ≤ r ∧ r < 32) (R y : Std.U64) (eR : R.val = 2 ^ r) (eq : y.val = w.toNat * 4294967297) :
    ∃ c : Std.U64, y / R = Result.ok c ∧ c.val < 4611686018427387904 ∧ low c.val = w.rotateRight r := by
  have pos : R.val ≠ 0 := by rw [eR]; exact Nat.ne_of_gt (Nat.two_pow_pos r)
  refine ⟨⟨y.val / R.val, Nat.lt_of_le_of_lt (Nat.div_le_self ..) y.bound⟩, UScalar.div_of_ne_zero _ _ pos, ?_, ?_⟩
  · change y.val / R.val < 2 ^ 62
    rw [eR]
    refine Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le (m := 18446744073709551616) (by rw [← size64]; exact y.bound) ?_)
    have := Nat.mul_le_mul_right (2 ^ 62) (Nat.pow_le_pow_right (n := 2) (by decide) hr.1)
    simpa using this
  · change low (y.val / R.val) = _
    rw [eR, eq, low_twice w r hr.2]

theorem big0 {x : Std.U64} {w : Word} (h : Fits x w) : Mixes (server.digest.big0 x) (Big0 w) := by
  obtain ⟨y, a, b, double, val, first, second, under, eq⟩ := mixes h 2 13 (by decide) (by decide) ⟨4, by decide⟩ ⟨8192, by decide⟩ rfl rfl
  obtain ⟨c, third, under', eq'⟩ := rotates 22 (by decide) ⟨4194304, by decide⟩ y rfl val
  refine ⟨_, by simp only [server.digest.big0, double, first, second, third, bind_ok, lift]; rfl, ?_, ?_⟩
  · rw [UScalar.xor_val]; exact Nat.xor_lt_two_pow (n := 62) under under'
  · rw [UScalar.xor_val, low_xor, eq, eq']; rfl

theorem big1 {x : Std.U64} {w : Word} (h : Fits x w) : Mixes (server.digest.big1 x) (Big1 w) := by
  obtain ⟨y, a, b, double, val, first, second, under, eq⟩ := mixes h 6 11 (by decide) (by decide) ⟨64, by decide⟩ ⟨2048, by decide⟩ rfl rfl
  obtain ⟨c, third, under', eq'⟩ := rotates 25 (by decide) ⟨33554432, by decide⟩ y rfl val
  refine ⟨_, by simp only [server.digest.big1, double, first, second, third, bind_ok, lift]; rfl, ?_, ?_⟩
  · rw [UScalar.xor_val]; exact Nat.xor_lt_two_pow (n := 62) under under'
  · rw [UScalar.xor_val, low_xor, eq, eq']; rfl

theorem choose (x y z : Word) : z ^^^ (x &&& (y ^^^ z)) = ch x y z := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [ch, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> rfl

theorem majority (x y z : Word) : (x &&& y) ^^^ (z &&& (x ^^^ y)) = maj x y z := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [maj, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> rfl

end AuthzProof.Sha256
