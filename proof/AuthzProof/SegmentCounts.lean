module
public import AuthzProof.Laws
public import AuthzProof.Hierarchy
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Card

/-! Exact counts of valid identifier spellings by byte length.
    `SegmentCounts` enumerates the allowed UTF-8 scalar encodings and proves
    the resulting cardinalities used by the region completion trie. -/

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SegmentCounts
open AuthzProof.Hierarchy

set_option linter.unusedSimpArgs false

theorem u8_size : UScalarTy.U8.size = 256 := rfl

abbrev mkU8 (n : Nat) (h : n < 256) : Std.U8 := ⟨n, by rw [u8_size]; exact h⟩

@[simp] theorem mkU8_val (n : Nat) (h : n < 256) : (mkU8 n h).val = n := rfl

macro "u8omega" : tactic => `(tactic| (first | (simp only [mkU8_val] at *; omega) | omega))

def AvoidByte (b : Std.U8) : Prop := b.val ≠ 37 ∧ b.val ≠ 47 ∧ b.val ≠ 92

abbrev S1 := {n : Fin 128 // n.val ≠ 37 ∧ n.val ≠ 47 ∧ n.val ≠ 92}
abbrev S2 := Fin 30 × Fin 64
abbrev S3E0 := Fin 32 × Fin 64
abbrev S3Mid := Fin 12 × Fin 64 × Fin 64
abbrev S3ED := Fin 32 × Fin 64
abbrev S3EE := Fin 2 × Fin 64 × Fin 64
abbrev S3 := S3E0 ⊕ (S3Mid ⊕ (S3ED ⊕ S3EE))
abbrev S4F0 := Fin 48 × Fin 64 × Fin 64
abbrev S4Mid := Fin 3 × Fin 64 × Fin 64 × Fin 64
abbrev S4F4 := Fin 16 × Fin 64 × Fin 64
abbrev S4 := S4F0 ⊕ (S4Mid ⊕ S4F4)

abbrev s1Byte (a : S1) : Std.U8 :=
  mkU8 (a.val.val) (by have := a.val.isLt; u8omega)

def s1Bytes (a : S1) : List Std.U8 := [s1Byte a]

def s2Bytes : S2 → List Std.U8
| (a, b) =>
  [mkU8 (194 + a.val) (by have := a.isLt; u8omega),
   mkU8 (128 + b.val) (by have := b.isLt; u8omega)]

def s3Bytes : S3 → List Std.U8
| .inl (b, c) =>
  [mkU8 (224) (by decide),
   mkU8 (160 + b.val) (by have := b.isLt; u8omega),
   mkU8 (128 + c.val) (by have := c.isLt; u8omega)]
| .inr (.inl (a, b, c)) =>
  [mkU8 (225 + a.val) (by have := a.isLt; u8omega),
   mkU8 (128 + b.val) (by have := b.isLt; u8omega),
   mkU8 (128 + c.val) (by have := c.isLt; u8omega)]
| .inr (.inr (.inl (b, c))) =>
  [mkU8 (237) (by decide),
   mkU8 (128 + b.val) (by have := b.isLt; u8omega),
   mkU8 (128 + c.val) (by have := c.isLt; u8omega)]
| .inr (.inr (.inr (a, b, c))) =>
  [mkU8 (238 + a.val) (by have := a.isLt; u8omega),
   mkU8 (128 + b.val) (by have := b.isLt; u8omega),
   mkU8 (128 + c.val) (by have := c.isLt; u8omega)]

def s4Bytes : S4 → List Std.U8
| .inl (b, c, d) =>
  [mkU8 (240) (by decide),
   mkU8 (144 + b.val) (by have := b.isLt; u8omega),
   mkU8 (128 + c.val) (by have := c.isLt; u8omega),
   mkU8 (128 + d.val) (by have := d.isLt; u8omega)]
| .inr (.inl (a, b, c, d)) =>
  [mkU8 (241 + a.val) (by have := a.isLt; u8omega),
   mkU8 (128 + b.val) (by have := b.isLt; u8omega),
   mkU8 (128 + c.val) (by have := c.isLt; u8omega),
   mkU8 (128 + d.val) (by have := d.isLt; u8omega)]
| .inr (.inr (b, c, d)) =>
  [mkU8 (244) (by decide),
   mkU8 (128 + b.val) (by have := b.isLt; u8omega),
   mkU8 (128 + c.val) (by have := c.isLt; u8omega),
   mkU8 (128 + d.val) (by have := d.isLt; u8omega)]

theorem cont128 (n : Nat) (h : n < 64) :
    Utf8Continuation (mkU8 (128 + n) (by u8omega)) := by
  unfold Utf8Continuation
  u8omega

private theorem s1_scalar (a : S1) :
    Utf8ScalarBytes (s1Bytes a) ∧ ∀ b ∈ s1Bytes a, AvoidByte b := by
  refine ⟨?_, ?_⟩
  · exact .ascii (by have := a.val.isLt; omega)
  · intro b hb
    simp [s1Bytes, s1Byte] at hb
    subst hb
    exact a.property

private theorem s2_scalar (a : S2) :
    Utf8ScalarBytes (s2Bytes a) ∧ ∀ b ∈ s2Bytes a, AvoidByte b := by
  rcases a with ⟨a, b⟩
  have ha := a.isLt
  have hb := b.isLt
  refine ⟨?_, ?_⟩
  · apply Utf8ScalarBytes.two (a := mkU8 (194 + a.val) (by u8omega))
      (b := mkU8 (128 + b.val) (by u8omega)) (by u8omega) ?_
    exact cont128 b.val hb
  · intro x hx
    simp [s2Bytes] at hx
    rcases hx with rfl | rfl <;> simp [AvoidByte] <;> u8omega

private theorem s3_e0_scalar (a : S3E0) :
    Utf8ScalarBytes (s3Bytes (.inl a)) ∧ ∀ b ∈ s3Bytes (.inl a), AvoidByte b := by
  rcases a with ⟨b, c⟩
  have hb := b.isLt
  have hc := c.isLt
  refine ⟨?_, ?_⟩
  · apply Utf8ScalarBytes.three (a := mkU8 (224) (by decide))
      (b := mkU8 (160 + b.val) (by u8omega)) (c := mkU8 (128 + c.val) (by u8omega))
      (by decide) ?_ ?_ ?_ ?_
    · constructor <;> u8omega
    · intro h; u8omega
    · intro h; u8omega
    · exact cont128 c.val hc
  · intro x hx
    simp [s3Bytes] at hx
    rcases hx with rfl | rfl | rfl <;> simp [AvoidByte] <;> u8omega

private theorem s3_mid_scalar (a : S3Mid) :
    Utf8ScalarBytes (s3Bytes (.inr (.inl a))) ∧
      ∀ b ∈ s3Bytes (.inr (.inl a)), AvoidByte b := by
  rcases a with ⟨a, b, c⟩
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  refine ⟨?_, ?_⟩
  · apply Utf8ScalarBytes.three (a := mkU8 (225 + a.val) (by u8omega))
      (b := mkU8 (128 + b.val) (by u8omega)) (c := mkU8 (128 + c.val) (by u8omega))
      (by u8omega) ?_ ?_ ?_ ?_
    · constructor <;> u8omega
    · intro h; u8omega
    · intro h; u8omega
    · exact cont128 c.val hc
  · intro x hx
    simp [s3Bytes] at hx
    rcases hx with rfl | rfl | rfl <;> simp [AvoidByte] <;> u8omega

private theorem s3_ed_scalar (a : S3ED) :
    Utf8ScalarBytes (s3Bytes (.inr (.inr (.inl a)))) ∧
      ∀ b ∈ s3Bytes (.inr (.inr (.inl a))), AvoidByte b := by
  rcases a with ⟨b, c⟩
  have hb := b.isLt
  have hc := c.isLt
  refine ⟨?_, ?_⟩
  · apply Utf8ScalarBytes.three (a := mkU8 (237) (by decide))
      (b := mkU8 (128 + b.val) (by u8omega)) (c := mkU8 (128 + c.val) (by u8omega))
      (by decide) ?_ ?_ ?_ ?_
    · constructor <;> u8omega
    · intro h; u8omega
    · intro h; u8omega
    · exact cont128 c.val hc
  · intro x hx
    simp [s3Bytes] at hx
    rcases hx with rfl | rfl | rfl <;> simp [AvoidByte] <;> u8omega

private theorem s3_ee_scalar (a : S3EE) :
    Utf8ScalarBytes (s3Bytes (.inr (.inr (.inr a)))) ∧
      ∀ b ∈ s3Bytes (.inr (.inr (.inr a))), AvoidByte b := by
  rcases a with ⟨a, b, c⟩
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  refine ⟨?_, ?_⟩
  · apply Utf8ScalarBytes.three (a := mkU8 (238 + a.val) (by u8omega))
      (b := mkU8 (128 + b.val) (by u8omega)) (c := mkU8 (128 + c.val) (by u8omega))
      (by u8omega) ?_ ?_ ?_ ?_
    · constructor <;> u8omega
    · intro h; u8omega
    · intro h; u8omega
    · exact cont128 c.val hc
  · intro x hx
    simp [s3Bytes] at hx
    rcases hx with rfl | rfl | rfl <;> simp [AvoidByte] <;> u8omega

private theorem s4_f0_scalar (a : S4F0) :
    Utf8ScalarBytes (s4Bytes (.inl a)) ∧ ∀ b ∈ s4Bytes (.inl a), AvoidByte b := by
  rcases a with ⟨b, c, d⟩
  have hb := b.isLt
  have hc := c.isLt
  have hd := d.isLt
  refine ⟨?_, ?_⟩
  · apply Utf8ScalarBytes.four (a := mkU8 (240) (by decide))
      (b := mkU8 (144 + b.val) (by u8omega)) (c := mkU8 (128 + c.val) (by u8omega))
      (d := mkU8 (128 + d.val) (by u8omega))
      (by decide) ?_ ?_ ?_ ?_ ?_
    · constructor <;> u8omega
    · intro h; u8omega
    · intro h; u8omega
    · exact cont128 c.val hc
    · exact cont128 d.val hd
  · intro x hx
    simp [s4Bytes] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [AvoidByte] <;> u8omega

private theorem s4_mid_scalar (a : S4Mid) :
    Utf8ScalarBytes (s4Bytes (.inr (.inl a))) ∧
      ∀ b ∈ s4Bytes (.inr (.inl a)), AvoidByte b := by
  rcases a with ⟨a, b, c, d⟩
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hd := d.isLt
  refine ⟨?_, ?_⟩
  · apply Utf8ScalarBytes.four (a := mkU8 (241 + a.val) (by u8omega))
      (b := mkU8 (128 + b.val) (by u8omega)) (c := mkU8 (128 + c.val) (by u8omega))
      (d := mkU8 (128 + d.val) (by u8omega))
      (by u8omega) ?_ ?_ ?_ ?_ ?_
    · constructor <;> u8omega
    · intro h; u8omega
    · intro h; u8omega
    · exact cont128 c.val hc
    · exact cont128 d.val hd
  · intro x hx
    simp [s4Bytes] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [AvoidByte] <;> u8omega

private theorem s4_f4_scalar (a : S4F4) :
    Utf8ScalarBytes (s4Bytes (.inr (.inr a))) ∧
      ∀ b ∈ s4Bytes (.inr (.inr a)), AvoidByte b := by
  rcases a with ⟨b, c, d⟩
  have hb := b.isLt
  have hc := c.isLt
  have hd := d.isLt
  refine ⟨?_, ?_⟩
  · apply Utf8ScalarBytes.four (a := mkU8 (244) (by decide))
      (b := mkU8 (128 + b.val) (by u8omega)) (c := mkU8 (128 + c.val) (by u8omega))
      (d := mkU8 (128 + d.val) (by u8omega))
      (by decide) ?_ ?_ ?_ ?_ ?_
    · constructor <;> u8omega
    · intro h; u8omega
    · intro h; u8omega
    · exact cont128 c.val hc
    · exact cont128 d.val hd
  · intro x hx
    simp [s4Bytes] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [AvoidByte] <;> u8omega

theorem s1_card : Fintype.card S1 = 125 := by
  set_option maxRecDepth 20000 in
  decide

theorem s2_card : Fintype.card S2 = 1920 := by
  simp [Fintype.card_prod, Fintype.card_fin]

theorem s3_card : Fintype.card S3 = 61440 := by
  simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

theorem s4_card : Fintype.card S4 = 1048576 := by
  simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

abbrev ScalarCode := S1 ⊕ (S2 ⊕ (S3 ⊕ S4))

def code1 (a : S1) : ScalarCode := .inl a
def code2 (a : S2) : ScalarCode := .inr (.inl a)
def code3 (a : S3) : ScalarCode := .inr (.inr (.inl a))
def code4 (a : S4) : ScalarCode := .inr (.inr (.inr a))

def scalarBytes : ScalarCode → List Std.U8
| .inl a => s1Bytes a
| .inr (.inl a) => s2Bytes a
| .inr (.inr (.inl a)) => s3Bytes a
| .inr (.inr (.inr a)) => s4Bytes a

theorem scalar_valid (c : ScalarCode) :
    Utf8ScalarBytes (scalarBytes c) ∧ ∀ b ∈ scalarBytes c, AvoidByte b := by
  rcases c with a | a | a | a
  · exact s1_scalar a
  · exact s2_scalar a
  · rcases a with a | a | a | a
    · exact s3_e0_scalar a
    · exact s3_mid_scalar a
    · exact s3_ed_scalar a
    · exact s3_ee_scalar a
  · rcases a with a | a | a
    · exact s4_f0_scalar a
    · exact s4_mid_scalar a
    · exact s4_f4_scalar a

def s1OfByte? (b : Std.U8) : Option S1 :=
  if h0 : b.val < 128 then
    if h1 : b.val ≠ 37 then
      if h2 : b.val ≠ 47 then
        if h3 : b.val ≠ 92 then
          some ⟨⟨b.val, h0⟩, h1, h2, h3⟩
        else none
      else none
    else none
  else none

theorem s1OfByte?_byte (a : S1) : s1OfByte? (s1Byte a) = some a := by
  rcases a with ⟨n, h1, h2, h3⟩
  rcases n with ⟨v, hv⟩
  simp only [s1Byte]
  simp [s1OfByte?, hv, h1, h2, h3]

def s3Decode (a b c : Std.U8) : Option S3 :=
  if hc : 128 ≤ c.val ∧ c.val < 192 then
    if h0 : a.val = 224 then
      if hb : 160 ≤ b.val ∧ b.val < 192 then
        some (.inl (⟨b.val - 160, by omega⟩, ⟨c.val - 128, by omega⟩))
      else none
    else if hm : 225 ≤ a.val ∧ a.val < 237 then
      if hb : 128 ≤ b.val ∧ b.val < 192 then
        some (.inr (.inl (⟨a.val - 225, by omega⟩, ⟨b.val - 128, by omega⟩,
          ⟨c.val - 128, by omega⟩)))
      else none
    else if hd : a.val = 237 then
      if hb : 128 ≤ b.val ∧ b.val < 160 then
        some (.inr (.inr (.inl (⟨b.val - 128, by omega⟩, ⟨c.val - 128, by omega⟩))))
      else none
    else if he : 238 ≤ a.val ∧ a.val < 240 then
      if hb : 128 ≤ b.val ∧ b.val < 192 then
        some (.inr (.inr (.inr (⟨a.val - 238, by omega⟩, ⟨b.val - 128, by omega⟩,
          ⟨c.val - 128, by omega⟩))))
      else none
    else none
  else none

def s4Decode (a b c d : Std.U8) : Option S4 :=
  if hc : 128 ≤ c.val ∧ c.val < 192 then
    if hd : 128 ≤ d.val ∧ d.val < 192 then
      if h0 : a.val = 240 then
        if hb : 144 ≤ b.val ∧ b.val < 192 then
          some (.inl (⟨b.val - 144, by omega⟩, ⟨c.val - 128, by omega⟩,
            ⟨d.val - 128, by omega⟩))
        else none
      else if hm : 241 ≤ a.val ∧ a.val < 244 then
        if hb : 128 ≤ b.val ∧ b.val < 192 then
          some (.inr (.inl (⟨a.val - 241, by omega⟩, ⟨b.val - 128, by omega⟩,
            ⟨c.val - 128, by omega⟩, ⟨d.val - 128, by omega⟩)))
        else none
      else if h4 : a.val = 244 then
        if hb : 128 ≤ b.val ∧ b.val < 144 then
          some (.inr (.inr (⟨b.val - 128, by omega⟩, ⟨c.val - 128, by omega⟩,
            ⟨d.val - 128, by omega⟩)))
        else none
      else none
    else none
  else none

def scalarDecode : List Std.U8 → Option ScalarCode
| [a] => (s1OfByte? a).map code1
| [a, b] =>
    if h : 194 ≤ a.val ∧ a.val < 224 ∧ 128 ≤ b.val ∧ b.val < 192 then
      some (code2 (⟨a.val - 194, by omega⟩, ⟨b.val - 128, by omega⟩))
    else none
| [a, b, c] => (s3Decode a b c).map code3
| [a, b, c, d] => (s4Decode a b c d).map code4
| _ => none

theorem s3Decode_e0 (b : Fin 32) (c : Fin 64) :
    s3Decode (mkU8 224 (by decide))
      (mkU8 (160 + b.val) (by have := b.isLt; u8omega))
      (mkU8 (128 + c.val) (by have := c.isLt; u8omega)) =
      some (.inl (b, c)) := by
  have hb := b.isLt; have hc := c.isLt
  unfold s3Decode
  simp only [mkU8_val]
  split_ifs <;> try omega
  simp only [Option.some.injEq, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.val_mk]
  omega

theorem s3Decode_mid (a : Fin 12) (b c : Fin 64) :
    s3Decode (mkU8 (225 + a.val) (by have := a.isLt; u8omega))
      (mkU8 (128 + b.val) (by have := b.isLt; u8omega))
      (mkU8 (128 + c.val) (by have := c.isLt; u8omega)) =
      some (.inr (.inl (a, b, c))) := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  unfold s3Decode
  simp only [mkU8_val]
  split_ifs <;> try omega
  simp only [Option.some.injEq, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.val_mk]
  omega

theorem s3Decode_ed (b : Fin 32) (c : Fin 64) :
    s3Decode (mkU8 237 (by decide))
      (mkU8 (128 + b.val) (by have := b.isLt; u8omega))
      (mkU8 (128 + c.val) (by have := c.isLt; u8omega)) =
      some (.inr (.inr (.inl (b, c)))) := by
  have hb := b.isLt; have hc := c.isLt
  unfold s3Decode
  simp only [mkU8_val]
  split_ifs <;> try omega
  simp only [Option.some.injEq, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.val_mk]
  omega

theorem s3Decode_ee (a : Fin 2) (b c : Fin 64) :
    s3Decode (mkU8 (238 + a.val) (by have := a.isLt; u8omega))
      (mkU8 (128 + b.val) (by have := b.isLt; u8omega))
      (mkU8 (128 + c.val) (by have := c.isLt; u8omega)) =
      some (.inr (.inr (.inr (a, b, c)))) := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  unfold s3Decode
  simp only [mkU8_val]
  split_ifs <;> try omega
  simp only [Option.some.injEq, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.val_mk]
  omega

theorem s4Decode_f0 (b : Fin 48) (c d : Fin 64) :
    s4Decode (mkU8 240 (by decide))
      (mkU8 (144 + b.val) (by have := b.isLt; u8omega))
      (mkU8 (128 + c.val) (by have := c.isLt; u8omega))
      (mkU8 (128 + d.val) (by have := d.isLt; u8omega)) =
      some (.inl (b, c, d)) := by
  have hb := b.isLt; have hc := c.isLt; have hd := d.isLt
  unfold s4Decode
  simp only [mkU8_val]
  split_ifs <;> try omega
  simp only [Option.some.injEq, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.val_mk]
  omega

theorem s4Decode_mid (a : Fin 3) (b c d : Fin 64) :
    s4Decode (mkU8 (241 + a.val) (by have := a.isLt; u8omega))
      (mkU8 (128 + b.val) (by have := b.isLt; u8omega))
      (mkU8 (128 + c.val) (by have := c.isLt; u8omega))
      (mkU8 (128 + d.val) (by have := d.isLt; u8omega)) =
      some (.inr (.inl (a, b, c, d))) := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt; have hd := d.isLt
  unfold s4Decode
  simp only [mkU8_val]
  split_ifs <;> try omega
  simp only [Option.some.injEq, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.val_mk]
  omega

theorem s4Decode_f4 (b : Fin 16) (c d : Fin 64) :
    s4Decode (mkU8 244 (by decide))
      (mkU8 (128 + b.val) (by have := b.isLt; u8omega))
      (mkU8 (128 + c.val) (by have := c.isLt; u8omega))
      (mkU8 (128 + d.val) (by have := d.isLt; u8omega)) =
      some (.inr (.inr (b, c, d))) := by
  have hb := b.isLt; have hc := c.isLt; have hd := d.isLt
  unfold s4Decode
  simp only [mkU8_val]
  split_ifs <;> try omega
  simp only [Option.some.injEq, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.val_mk]
  omega

theorem scalarDecode_bytes (c : ScalarCode) : scalarDecode (scalarBytes c) = some c := by
  rcases c with a | a | a | a
  · rcases a with ⟨n, h1, h2, h3⟩
    rcases n with ⟨v, hv⟩
    simp only [scalarBytes, s1Bytes, s1Byte]
    have hs : s1OfByte? (mkU8 v (by have := hv; u8omega)) =
        some ⟨⟨v, hv⟩, h1, h2, h3⟩ := by
      simp [s1OfByte?, hv, h1, h2, h3]
    simpa [scalarDecode, code1] using congrArg (Option.map code1) hs
  · rcases a with ⟨a, b⟩
    rcases a with ⟨av, ha⟩; rcases b with ⟨bv, hb⟩
    simp only [scalarBytes, s2Bytes, scalarDecode, mkU8_val]
    have hr : 194 ≤ 194 + av ∧ 194 + av < 224 ∧ 128 ≤ 128 + bv ∧ 128 + bv < 192 := by
      omega
    rw [dite_eq_left hr]
    simp only [Option.some.injEq, code2, Sum.inr.injEq, Sum.inl.injEq,
      Prod.mk.injEq, Fin.ext_iff, Fin.val_mk]
    constructor <;> omega
  · rcases a with a | a | a | a
    · rcases a with ⟨b, c⟩
      rcases b with ⟨bv, hb⟩; rcases c with ⟨cv, hc⟩
      have hdec := s3Decode_e0 ⟨bv, hb⟩ ⟨cv, hc⟩
      have hlist : s3Bytes (.inl (⟨bv, hb⟩, ⟨cv, hc⟩)) =
          [mkU8 224 (by decide),
           mkU8 (160 + bv) (by have := hb; u8omega),
           mkU8 (128 + cv) (by have := hc; u8omega)] := rfl
      simp only [scalarBytes, scalarDecode, hlist]
      simp [hdec, code3]
    · rcases a with ⟨a, b, c⟩
      rcases a with ⟨av, ha⟩; rcases b with ⟨bv, hb⟩; rcases c with ⟨cv, hc⟩
      have hdec := s3Decode_mid ⟨av, ha⟩ ⟨bv, hb⟩ ⟨cv, hc⟩
      have hlist : s3Bytes (.inr (.inl (⟨av, ha⟩, ⟨bv, hb⟩, ⟨cv, hc⟩))) =
          [mkU8 (225 + av) (by have := ha; u8omega),
           mkU8 (128 + bv) (by have := hb; u8omega),
           mkU8 (128 + cv) (by have := hc; u8omega)] := rfl
      simp only [scalarBytes, scalarDecode, hlist]
      simp [hdec, code3]
    · rcases a with ⟨b, c⟩
      rcases b with ⟨bv, hb⟩; rcases c with ⟨cv, hc⟩
      have hdec := s3Decode_ed ⟨bv, hb⟩ ⟨cv, hc⟩
      have hlist : s3Bytes (.inr (.inr (.inl (⟨bv, hb⟩, ⟨cv, hc⟩)))) =
          [mkU8 237 (by decide),
           mkU8 (128 + bv) (by have := hb; u8omega),
           mkU8 (128 + cv) (by have := hc; u8omega)] := rfl
      simp only [scalarBytes, scalarDecode, hlist]
      simp [hdec, code3]
    · rcases a with ⟨a, b, c⟩
      rcases a with ⟨av, ha⟩; rcases b with ⟨bv, hb⟩; rcases c with ⟨cv, hc⟩
      have hdec := s3Decode_ee ⟨av, ha⟩ ⟨bv, hb⟩ ⟨cv, hc⟩
      have hlist : s3Bytes (.inr (.inr (.inr (⟨av, ha⟩, ⟨bv, hb⟩, ⟨cv, hc⟩)))) =
          [mkU8 (238 + av) (by have := ha; u8omega),
           mkU8 (128 + bv) (by have := hb; u8omega),
           mkU8 (128 + cv) (by have := hc; u8omega)] := rfl
      simp only [scalarBytes, scalarDecode, hlist]
      simp [hdec, code3]
  · rcases a with a | a | a
    · rcases a with ⟨b, c, d⟩
      rcases b with ⟨bv, hb⟩; rcases c with ⟨cv, hc⟩; rcases d with ⟨dv, hd⟩
      have hdec := s4Decode_f0 ⟨bv, hb⟩ ⟨cv, hc⟩ ⟨dv, hd⟩
      have hlist : s4Bytes (.inl (⟨bv, hb⟩, ⟨cv, hc⟩, ⟨dv, hd⟩)) =
          [mkU8 240 (by decide),
           mkU8 (144 + bv) (by have := hb; u8omega),
           mkU8 (128 + cv) (by have := hc; u8omega),
           mkU8 (128 + dv) (by have := hd; u8omega)] := rfl
      simp only [scalarBytes, scalarDecode, hlist]
      simp [hdec, code4]
    · rcases a with ⟨a, b, c, d⟩
      rcases a with ⟨av, ha⟩; rcases b with ⟨bv, hb⟩
      rcases c with ⟨cv, hc⟩; rcases d with ⟨dv, hd⟩
      have hdec := s4Decode_mid ⟨av, ha⟩ ⟨bv, hb⟩ ⟨cv, hc⟩ ⟨dv, hd⟩
      have hlist : s4Bytes (.inr (.inl (⟨av, ha⟩, ⟨bv, hb⟩, ⟨cv, hc⟩, ⟨dv, hd⟩))) =
          [mkU8 (241 + av) (by have := ha; u8omega),
           mkU8 (128 + bv) (by have := hb; u8omega),
           mkU8 (128 + cv) (by have := hc; u8omega),
           mkU8 (128 + dv) (by have := hd; u8omega)] := rfl
      simp only [scalarBytes, scalarDecode, hlist]
      simp [hdec, code4]
    · rcases a with ⟨b, c, d⟩
      rcases b with ⟨bv, hb⟩; rcases c with ⟨cv, hc⟩; rcases d with ⟨dv, hd⟩
      have hdec := s4Decode_f4 ⟨bv, hb⟩ ⟨cv, hc⟩ ⟨dv, hd⟩
      have hlist : s4Bytes (.inr (.inr (⟨bv, hb⟩, ⟨cv, hc⟩, ⟨dv, hd⟩))) =
          [mkU8 244 (by decide),
           mkU8 (128 + bv) (by have := hb; u8omega),
           mkU8 (128 + cv) (by have := hc; u8omega),
           mkU8 (128 + dv) (by have := hd; u8omega)] := rfl
      simp only [scalarBytes, scalarDecode, hlist]
      simp [hdec, code4]

theorem scalarBytes_injective : Function.Injective scalarBytes := by
  intro x y h
  have hd := congrArg scalarDecode h
  rw [scalarDecode_bytes x, scalarDecode_bytes y] at hd
  exact Option.some.inj hd

private theorem list_eq1 {x a : Std.U8} (h : x.val = a.val) :
    ([x] : List Std.U8) = [a] := by
  simp [UScalar.val_inj h]

private theorem list_eq2 {x1 x2 a1 a2 : Std.U8}
    (h1 : x1.val = a1.val) (h2 : x2.val = a2.val) :
    ([x1, x2] : List Std.U8) = [a1, a2] := by
  simp [UScalar.val_inj h1, UScalar.val_inj h2]

private theorem list_eq3 {x1 x2 x3 a1 a2 a3 : Std.U8}
    (h1 : x1.val = a1.val) (h2 : x2.val = a2.val) (h3 : x3.val = a3.val) :
    ([x1, x2, x3] : List Std.U8) = [a1, a2, a3] := by
  simp [UScalar.val_inj h1, UScalar.val_inj h2, UScalar.val_inj h3]

private theorem list_eq4 {x1 x2 x3 x4 a1 a2 a3 a4 : Std.U8}
    (h1 : x1.val = a1.val) (h2 : x2.val = a2.val) (h3 : x3.val = a3.val)
    (h4 : x4.val = a4.val) :
    ([x1, x2, x3, x4] : List Std.U8) = [a1, a2, a3, a4] := by
  simp [UScalar.val_inj h1, UScalar.val_inj h2, UScalar.val_inj h3, UScalar.val_inj h4]

theorem scalarBytes_surjective (u : List Std.U8) (valid : Utf8ScalarBytes u)
    (avoid : ∀ b ∈ u, AvoidByte b) :
    ∃ c : ScalarCode, scalarBytes c = u := by
  cases valid with
  | @ascii a ha =>
    have hav := avoid a (by simp)
    refine ⟨code1 ⟨⟨a.val, ha⟩, hav.1, hav.2.1, hav.2.2⟩, ?_⟩
    simp only [scalarBytes, code1, s1Bytes, s1Byte]
  | @two a b ha hb =>
    have hb' : 128 ≤ b.val ∧ b.val < 192 := hb
    refine ⟨code2 (⟨a.val - 194, by omega⟩, ⟨b.val - 128, by omega⟩), ?_⟩
    simp only [scalarBytes, code2, s2Bytes]
    apply list_eq2 <;> simp <;> omega
  | @three a b c ha hb over surr hc =>
    have hb' : 128 ≤ b.val ∧ b.val < 192 := hb
    have hc' : 128 ≤ c.val ∧ c.val < 192 := hc
    by_cases h224 : a.val = 224
    · have hge := over h224
      refine ⟨code3 (.inl (⟨b.val - 160, by omega⟩, ⟨c.val - 128, by omega⟩)), ?_⟩
      simp only [scalarBytes, code3, s3Bytes]
      apply list_eq3 <;> simp <;> omega
    · by_cases hmid : 225 ≤ a.val ∧ a.val < 237
      · refine ⟨code3 (.inr (.inl (⟨a.val - 225, by omega⟩, ⟨b.val - 128, by omega⟩,
            ⟨c.val - 128, by omega⟩))), ?_⟩
        simp only [scalarBytes, code3, s3Bytes]
        apply list_eq3 <;> simp <;> omega
      · by_cases h237 : a.val = 237
        · have hlt := surr h237
          refine ⟨code3 (.inr (.inr (.inl (⟨b.val - 128, by omega⟩,
            ⟨c.val - 128, by omega⟩)))), ?_⟩
          simp only [scalarBytes, code3, s3Bytes]
          apply list_eq3 <;> simp <;> omega
        · have hee : 238 ≤ a.val ∧ a.val < 240 := by omega
          refine ⟨code3 (.inr (.inr (.inr (⟨a.val - 238, by omega⟩,
            ⟨b.val - 128, by omega⟩, ⟨c.val - 128, by omega⟩)))), ?_⟩
          simp only [scalarBytes, code3, s3Bytes]
          apply list_eq3 <;> simp <;> omega
  | @four a b c d ha hb over inrange hc hd =>
    have hb' : 128 ≤ b.val ∧ b.val < 192 := hb
    have hc' : 128 ≤ c.val ∧ c.val < 192 := hc
    have hd' : 128 ≤ d.val ∧ d.val < 192 := hd
    by_cases h240 : a.val = 240
    · have hge := over h240
      refine ⟨code4 (.inl (⟨b.val - 144, by omega⟩, ⟨c.val - 128, by omega⟩,
        ⟨d.val - 128, by omega⟩)), ?_⟩
      simp only [scalarBytes, code4, s4Bytes]
      apply list_eq4 <;> simp <;> omega
    · by_cases hmid : 241 ≤ a.val ∧ a.val < 244
      · refine ⟨code4 (.inr (.inl (⟨a.val - 241, by omega⟩, ⟨b.val - 128, by omega⟩,
          ⟨c.val - 128, by omega⟩, ⟨d.val - 128, by omega⟩))), ?_⟩
        simp only [scalarBytes, code4, s4Bytes]
        apply list_eq4 <;> simp <;> omega
      · have h244 : a.val = 244 := by omega
        have hlt := inrange h244
        refine ⟨code4 (.inr (.inr (⟨b.val - 128, by omega⟩, ⟨c.val - 128, by omega⟩,
          ⟨d.val - 128, by omega⟩))), ?_⟩
        simp only [scalarBytes, code4, s4Bytes]
        apply list_eq4 <;> simp <;> omega

inductive Encoded : Nat → Type
  | nil : Encoded 0
  | one (a : S1) {n} : Encoded n → Encoded (n + 1)
  | two (a : S2) {n} : Encoded n → Encoded (n + 2)
  | three (a : S3) {n} : Encoded n → Encoded (n + 3)
  | four (a : S4) {n} : Encoded n → Encoded (n + 4)

def Rep : Nat → Type
  | 0 => Unit
  | 1 => S1 × Encoded 0
  | 2 => (S1 × Encoded 1) ⊕ (S2 × Encoded 0)
  | 3 => (S1 × Encoded 2) ⊕ ((S2 × Encoded 1) ⊕ (S3 × Encoded 0))
  | n + 4 =>
      (S1 × Encoded (n + 3)) ⊕
        ((S2 × Encoded (n + 2)) ⊕ ((S3 × Encoded (n + 1)) ⊕ (S4 × Encoded n)))

def Encoded.equiv : (n : Nat) → Encoded n ≃ Rep n
  | 0 => {
      toFun := fun _ => ()
      invFun := fun _ => .nil
      left_inv := by intro x; cases x; rfl
      right_inv := by intro x; cases x; rfl }
  | 1 => {
      toFun := fun x => match x with | .one a rest => (a, rest)
      invFun := fun p => .one p.1 p.2
      left_inv := by intro x; cases x with | one a rest => rfl
      right_inv := by intro p; rcases p with ⟨a, rest⟩; rfl }
  | 2 => {
      toFun := fun x => match x with
        | .one a rest => .inl (a, rest)
        | .two a rest => .inr (a, rest)
      invFun := fun x => match x with
        | .inl (a, rest) => .one a rest
        | .inr (a, rest) => .two a rest
      left_inv := by
        intro x
        cases x with
        | one a rest => rfl
        | two a rest => rfl
      right_inv := by
        intro x
        rcases x with ⟨a, rest⟩ | ⟨a, rest⟩ <;> rfl }
  | 3 => {
      toFun := fun x => match x with
        | .one a rest => .inl (a, rest)
        | .two a rest => .inr (.inl (a, rest))
        | .three a rest => .inr (.inr (a, rest))
      invFun := fun x => match x with
        | .inl (a, rest) => .one a rest
        | .inr (.inl (a, rest)) => .two a rest
        | .inr (.inr (a, rest)) => .three a rest
      left_inv := by
        intro x
        cases x with
        | one a rest => rfl
        | two a rest => rfl
        | three a rest => rfl
      right_inv := by
        intro x
        rcases x with ⟨a, rest⟩ | ⟨a, rest⟩ | ⟨a, rest⟩ <;> rfl }
  | n + 4 => {
      toFun := fun x => match x with
        | .one a rest => .inl (a, rest)
        | .two a rest => .inr (.inl (a, rest))
        | .three a rest => .inr (.inr (.inl (a, rest)))
        | .four a rest => .inr (.inr (.inr (a, rest)))
      invFun := fun x => match x with
        | .inl (a, rest) => .one a rest
        | .inr (.inl (a, rest)) => .two a rest
        | .inr (.inr (.inl (a, rest))) => .three a rest
        | .inr (.inr (.inr (a, rest))) => .four a rest
      left_inv := by
        intro x
        cases x with
        | one a rest => rfl
        | two a rest => rfl
        | three a rest => rfl
        | four a rest => rfl
      right_inv := by
        intro x
        rcases x with ⟨a, rest⟩ | ⟨a, rest⟩ | ⟨a, rest⟩ | ⟨a, rest⟩ <;> rfl }


def Encoded.fintype : (n : Nat) → Fintype (Encoded n)
  | 0 =>
      letI : Fintype (Rep 0) := inferInstanceAs (Fintype Unit)
      Fintype.ofEquiv (Rep 0) (Encoded.equiv 0).symm
  | 1 =>
      letI : Fintype (Encoded 0) := Encoded.fintype 0
      letI : Fintype (Rep 1) := inferInstanceAs (Fintype (S1 × Encoded 0))
      Fintype.ofEquiv (Rep 1) (Encoded.equiv 1).symm
  | 2 =>
      letI : Fintype (Encoded 0) := Encoded.fintype 0
      letI : Fintype (Encoded 1) := Encoded.fintype 1
      letI : Fintype (Rep 2) :=
        inferInstanceAs (Fintype ((S1 × Encoded 1) ⊕ (S2 × Encoded 0)))
      Fintype.ofEquiv (Rep 2) (Encoded.equiv 2).symm
  | 3 =>
      letI : Fintype (Encoded 0) := Encoded.fintype 0
      letI : Fintype (Encoded 1) := Encoded.fintype 1
      letI : Fintype (Encoded 2) := Encoded.fintype 2
      letI : Fintype (Rep 3) :=
        inferInstanceAs (Fintype ((S1 × Encoded 2) ⊕ ((S2 × Encoded 1) ⊕ (S3 × Encoded 0))))
      Fintype.ofEquiv (Rep 3) (Encoded.equiv 3).symm
  | n + 4 =>
      letI : Fintype (Encoded n) := Encoded.fintype n
      letI : Fintype (Encoded (n + 1)) := Encoded.fintype (n + 1)
      letI : Fintype (Encoded (n + 2)) := Encoded.fintype (n + 2)
      letI : Fintype (Encoded (n + 3)) := Encoded.fintype (n + 3)
      letI : Fintype (Rep (n + 4)) :=
        inferInstanceAs (Fintype ((S1 × Encoded (n + 3)) ⊕
          ((S2 × Encoded (n + 2)) ⊕ ((S3 × Encoded (n + 1)) ⊕ (S4 × Encoded n)))))
      Fintype.ofEquiv (Rep (n + 4)) (Encoded.equiv (n + 4)).symm
termination_by n => n
decreasing_by all_goals omega

instance instFintypeEncoded (n : Nat) : Fintype (Encoded n) := Encoded.fintype n

@[instance_reducible] def Rep.fintype : (n : Nat) → Fintype (Rep n)
  | 0 => inferInstanceAs (Fintype Unit)
  | 1 => inferInstanceAs (Fintype (S1 × Encoded 0))
  | 2 => inferInstanceAs (Fintype ((S1 × Encoded 1) ⊕ (S2 × Encoded 0)))
  | 3 => inferInstanceAs (Fintype ((S1 × Encoded 2) ⊕
      ((S2 × Encoded 1) ⊕ (S3 × Encoded 0))))
  | n + 4 => inferInstanceAs (Fintype ((S1 × Encoded (n + 3)) ⊕
      ((S2 × Encoded (n + 2)) ⊕ ((S3 × Encoded (n + 1)) ⊕ (S4 × Encoded n)))))

instance instFintypeRep (n : Nat) : Fintype (Rep n) := Rep.fintype n

def encCard : Nat → Nat
  | 0 => 1
  | 1 => 125
  | 2 => 17545
  | 3 => 2494565
  | n + 4 =>
      125 * encCard (n + 3) + 1920 * encCard (n + 2) +
        61440 * encCard (n + 1) + 1048576 * encCard n

theorem encoded_card (n : Nat) : Fintype.card (Encoded n) = encCard n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      let e : Encoded 0 ≃ Unit := Encoded.equiv 0
      rw [Fintype.card_congr e]
      simp [encCard]
    | 1 =>
      have h0 := ih 0 (by omega)
      let e : Encoded 1 ≃ (S1 × Encoded 0) := Encoded.equiv 1
      rw [Fintype.card_congr e]
      simp [encCard, Fintype.card_prod, h0, s1_card]
    | 2 =>
      have h0 := ih 0 (by omega)
      have h1 := ih 1 (by omega)
      let e : Encoded 2 ≃ ((S1 × Encoded 1) ⊕ (S2 × Encoded 0)) := Encoded.equiv 2
      rw [Fintype.card_congr e]
      simp [encCard, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
        h0, h1, s1_card, s2_card]
    | 3 =>
      have h0 := ih 0 (by omega)
      have h1 := ih 1 (by omega)
      have h2 := ih 2 (by omega)
      let e : Encoded 3 ≃ ((S1 × Encoded 2) ⊕ ((S2 × Encoded 1) ⊕ (S3 × Encoded 0))) :=
        Encoded.equiv 3
      rw [Fintype.card_congr e]
      simp [encCard, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
        h0, h1, h2, s1_card, s2_card, s3_card]
    | k + 4 =>
      have h0 := ih k (by omega)
      have h1 := ih (k + 1) (by omega)
      have h2 := ih (k + 2) (by omega)
      have h3 := ih (k + 3) (by omega)
      let e : Encoded (k + 4) ≃
          ((S1 × Encoded (k + 3)) ⊕
            ((S2 × Encoded (k + 2)) ⊕ ((S3 × Encoded (k + 1)) ⊕ (S4 × Encoded k)))) :=
        Encoded.equiv (k + 4)
      rw [Fintype.card_congr e]
      simp only [encCard, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
        h0, h1, h2, h3, s1_card, s2_card, s3_card, s4_card]
      omega

def Encoded.bytes : {n : Nat} → Encoded n → List Std.U8
  | _, .nil => []
  | _, .one a rest => s1Bytes a ++ Encoded.bytes rest
  | _, .two a rest => s2Bytes a ++ Encoded.bytes rest
  | _, .three a rest => s3Bytes a ++ Encoded.bytes rest
  | _, .four a rest => s4Bytes a ++ Encoded.bytes rest

private theorem s1Bytes_length (a : S1) : (s1Bytes a).length = 1 := rfl

private theorem s2Bytes_length (a : S2) : (s2Bytes a).length = 2 := by
  rcases a with ⟨x, y⟩; rfl

private theorem s3Bytes_length (a : S3) : (s3Bytes a).length = 3 := by
  rcases a with a | a | a | a
  · rcases a with ⟨b, c⟩; rfl
  · rcases a with ⟨a, b, c⟩; rfl
  · rcases a with ⟨b, c⟩; rfl
  · rcases a with ⟨a, b, c⟩; rfl

private theorem s4Bytes_length (a : S4) : (s4Bytes a).length = 4 := by
  rcases a with a | a | a
  · rcases a with ⟨b, c, d⟩; rfl
  · rcases a with ⟨a, b, c, d⟩; rfl
  · rcases a with ⟨b, c, d⟩; rfl

theorem Encoded.bytes_length {n : Nat} (x : Encoded n) :
    (Encoded.bytes x).length = n := by
  induction x with
  | nil => rfl
  | one a rest ih =>
    simp only [Encoded.bytes, List.length_append, s1Bytes_length, ih]; omega
  | two a rest ih =>
    simp only [Encoded.bytes, List.length_append, s2Bytes_length, ih]; omega
  | three a rest ih =>
    simp only [Encoded.bytes, List.length_append, s3Bytes_length, ih]; omega
  | four a rest ih =>
    simp only [Encoded.bytes, List.length_append, s4Bytes_length, ih]; omega

theorem Encoded.bytes_valid {n : Nat} (x : Encoded n) :
    Utf8Valid (Encoded.bytes x) ∧ ∀ b ∈ Encoded.bytes x, AvoidByte b := by
  induction x with
  | nil => exact ⟨.nil, by simp [Encoded.bytes]⟩
  | one a rest ih =>
    have hsc := scalar_valid (code1 a)
    simp only [code1] at hsc
    refine ⟨?_, ?_⟩
    · simp only [Encoded.bytes]
      exact .cons hsc.1 ih.1
    · intro b hb
      simp only [Encoded.bytes, List.mem_append] at hb
      rcases hb with hb | hb
      · exact hsc.2 b hb
      · exact ih.2 b hb
  | two a rest ih =>
    have hsc := scalar_valid (code2 a)
    simp only [code2] at hsc
    refine ⟨?_, ?_⟩
    · simp only [Encoded.bytes]
      exact .cons hsc.1 ih.1
    · intro b hb
      simp only [Encoded.bytes, List.mem_append] at hb
      rcases hb with hb | hb
      · exact hsc.2 b hb
      · exact ih.2 b hb
  | three a rest ih =>
    have hsc := scalar_valid (code3 a)
    simp only [code3] at hsc
    refine ⟨?_, ?_⟩
    · simp only [Encoded.bytes]
      exact .cons hsc.1 ih.1
    · intro b hb
      simp only [Encoded.bytes, List.mem_append] at hb
      rcases hb with hb | hb
      · exact hsc.2 b hb
      · exact ih.2 b hb
  | four a rest ih =>
    have hsc := scalar_valid (code4 a)
    simp only [code4] at hsc
    refine ⟨?_, ?_⟩
    · simp only [Encoded.bytes]
      exact .cons hsc.1 ih.1
    · intro b hb
      simp only [Encoded.bytes, List.mem_append] at hb
      rcases hb with hb | hb
      · exact hsc.2 b hb
      · exact ih.2 b hb

def decodeHead : List Std.U8 → Option (ScalarCode × List Std.U8)
  | [] => none
  | a :: rest =>
      if a.val < 128 then
        (s1OfByte? a).map fun x => (code1 x, rest)
      else if a.val < 194 ∨ 244 < a.val then none
      else if a.val < 224 then
        match rest with
        | b :: tail =>
          match scalarDecode [a, b] with
          | some c => some (c, tail)
          | none => none
        | [] => none
      else if a.val < 240 then
        match rest with
        | b :: c :: tail =>
          match scalarDecode [a, b, c] with
          | some sc => some (sc, tail)
          | none => none
        | _ => none
      else
        match rest with
        | b :: c :: d :: tail =>
          match scalarDecode [a, b, c, d] with
          | some sc => some (sc, tail)
          | none => none
        | _ => none

theorem decodeHead_scalar (c : ScalarCode) (rest : List Std.U8) :
    decodeHead (scalarBytes c ++ rest) = some (c, rest) := by
  rcases c with a | a | a | a
  · rcases a with ⟨n, h1, h2, h3⟩
    rcases n with ⟨v, hv⟩
    have hs : s1OfByte? (mkU8 v (by have := hv; u8omega)) =
        some ⟨⟨v, hv⟩, h1, h2, h3⟩ := by
      simp [s1OfByte?, hv, h1, h2, h3]
    simp only [scalarBytes, s1Bytes, s1Byte, List.cons_append, List.nil_append]
    unfold decodeHead
    simp only [mkU8_val, show v < 128 by omega, ↓reduceIte, hs, Option.map_some, code1]
  · rcases a with ⟨a, b⟩
    rcases a with ⟨av, ha⟩; rcases b with ⟨bv, hb⟩
    have hdec : scalarDecode
        [mkU8 (194 + av) (by have := ha; u8omega),
         mkU8 (128 + bv) (by have := hb; u8omega)] =
        some (code2 (⟨av, ha⟩, ⟨bv, hb⟩)) := by
      have := scalarDecode_bytes (code2 (⟨av, ha⟩, ⟨bv, hb⟩))
      simpa [scalarBytes, code2, s2Bytes] using this
    simp only [scalarBytes, s2Bytes, List.cons_append, List.nil_append]
    unfold decodeHead
    simp only [mkU8_val]
    have h1 : ¬ 194 + av < 128 := by omega
    have h2 : ¬ (194 + av < 194 ∨ 244 < 194 + av) := by omega
    have h3 : 194 + av < 224 := by omega
    simp only [h1, h2, h3, ↓reduceIte, hdec, code2]
  · rcases a with a | a | a | a
    · rcases a with ⟨b, cc⟩
      rcases b with ⟨bv, hb⟩; rcases cc with ⟨cv, hc⟩
      have hdec := scalarDecode_bytes (code3 (.inl (⟨bv, hb⟩, ⟨cv, hc⟩)))
      simp only [scalarBytes, code3, s3Bytes] at hdec
      simp only [scalarBytes, code3, s3Bytes, List.cons_append, List.nil_append]
      unfold decodeHead
      simp only [mkU8_val]
      have h1 : ¬ 224 < 128 := by omega
      have h2 : ¬ (224 < 194 ∨ 244 < 224) := by omega
      have h3 : ¬ 224 < 224 := by omega
      have h4 : 224 < 240 := by omega
      simp only [h1, h2, h3, h4, ↓reduceIte, hdec, code3, code4]
    · rcases a with ⟨a0, b, cc⟩
      rcases a0 with ⟨av, ha⟩; rcases b with ⟨bv, hb⟩; rcases cc with ⟨cv, hc⟩
      have hdec := scalarDecode_bytes (code3 (.inr (.inl (⟨av, ha⟩, ⟨bv, hb⟩, ⟨cv, hc⟩))))
      simp only [scalarBytes, code3, s3Bytes] at hdec
      simp only [scalarBytes, code3, s3Bytes, List.cons_append, List.nil_append]
      unfold decodeHead
      simp only [mkU8_val]
      have h1 : ¬ 225 + av < 128 := by omega
      have h2 : ¬ (225 + av < 194 ∨ 244 < 225 + av) := by omega
      have h3 : ¬ 225 + av < 224 := by omega
      have h4 : 225 + av < 240 := by omega
      simp only [h1, h2, h3, h4, ↓reduceIte, hdec, code3, code4]
    · rcases a with ⟨b, cc⟩
      rcases b with ⟨bv, hb⟩; rcases cc with ⟨cv, hc⟩
      have hdec := scalarDecode_bytes (code3 (.inr (.inr (.inl (⟨bv, hb⟩, ⟨cv, hc⟩)))))
      simp only [scalarBytes, code3, s3Bytes] at hdec
      simp only [scalarBytes, code3, s3Bytes, List.cons_append, List.nil_append]
      unfold decodeHead
      simp only [mkU8_val]
      have h1 : ¬ 237 < 128 := by omega
      have h2 : ¬ (237 < 194 ∨ 244 < 237) := by omega
      have h3 : ¬ 237 < 224 := by omega
      have h4 : 237 < 240 := by omega
      simp only [h1, h2, h3, h4, ↓reduceIte, hdec, code3, code4]
    · rcases a with ⟨a0, b, cc⟩
      rcases a0 with ⟨av, ha⟩; rcases b with ⟨bv, hb⟩; rcases cc with ⟨cv, hc⟩
      have hdec := scalarDecode_bytes (code3 (.inr (.inr (.inr (⟨av, ha⟩, ⟨bv, hb⟩, ⟨cv, hc⟩)))))
      simp only [scalarBytes, code3, s3Bytes] at hdec
      simp only [scalarBytes, code3, s3Bytes, List.cons_append, List.nil_append]
      unfold decodeHead
      simp only [mkU8_val]
      have h1 : ¬ 238 + av < 128 := by omega
      have h2 : ¬ (238 + av < 194 ∨ 244 < 238 + av) := by omega
      have h3 : ¬ 238 + av < 224 := by omega
      have h4 : 238 + av < 240 := by omega
      simp only [h1, h2, h3, h4, ↓reduceIte, hdec, code3, code4]
  · rcases a with a | a | a
    · rcases a with ⟨b, cc, dd⟩
      rcases b with ⟨bv, hb⟩; rcases cc with ⟨cv, hc⟩; rcases dd with ⟨dv, hd⟩
      have hdec := scalarDecode_bytes (code4 (.inl (⟨bv, hb⟩, ⟨cv, hc⟩, ⟨dv, hd⟩)))
      simp only [scalarBytes, code4, s4Bytes] at hdec
      simp only [scalarBytes, code4, s4Bytes, List.cons_append, List.nil_append]
      unfold decodeHead
      simp only [mkU8_val]
      have h1 : ¬ 240 < 128 := by omega
      have h2 : ¬ (240 < 194 ∨ 244 < 240) := by omega
      have h3 : ¬ 240 < 224 := by omega
      have h4 : ¬ 240 < 240 := by omega
      simp only [h1, h2, h3, h4, ↓reduceIte, hdec, code3, code4]
    · rcases a with ⟨a0, b, cc, dd⟩
      rcases a0 with ⟨av, ha⟩; rcases b with ⟨bv, hb⟩
      rcases cc with ⟨cv, hc⟩; rcases dd with ⟨dv, hd⟩
      have hdec := scalarDecode_bytes
        (code4 (.inr (.inl (⟨av, ha⟩, ⟨bv, hb⟩, ⟨cv, hc⟩, ⟨dv, hd⟩))))
      simp only [scalarBytes, code4, s4Bytes] at hdec
      simp only [scalarBytes, code4, s4Bytes, List.cons_append, List.nil_append]
      unfold decodeHead
      simp only [mkU8_val]
      have h1 : ¬ 241 + av < 128 := by omega
      have h2 : ¬ (241 + av < 194 ∨ 244 < 241 + av) := by omega
      have h3 : ¬ 241 + av < 224 := by omega
      have h4 : ¬ 241 + av < 240 := by omega
      simp only [h1, h2, h3, h4, ↓reduceIte, hdec, code3, code4]
    · rcases a with ⟨b, cc, dd⟩
      rcases b with ⟨bv, hb⟩; rcases cc with ⟨cv, hc⟩; rcases dd with ⟨dv, hd⟩
      have hdec := scalarDecode_bytes (code4 (.inr (.inr (⟨bv, hb⟩, ⟨cv, hc⟩, ⟨dv, hd⟩))))
      simp only [scalarBytes, code4, s4Bytes] at hdec
      simp only [scalarBytes, code4, s4Bytes, List.cons_append, List.nil_append]
      unfold decodeHead
      simp only [mkU8_val]
      have h1 : ¬ 244 < 128 := by omega
      have h2 : ¬ (244 < 194 ∨ 244 < 244) := by omega
      have h3 : ¬ 244 < 224 := by omega
      have h4 : ¬ 244 < 240 := by omega
      simp only [h1, h2, h3, h4, ↓reduceIte, hdec, code3, code4]

private theorem decodeHead_s1 (a : S1) (r : List Std.U8) :
    decodeHead (s1Bytes a ++ r) = some (code1 a, r) := by
  simpa [scalarBytes, code1] using decodeHead_scalar (code1 a) r

private theorem decodeHead_s2 (a : S2) (r : List Std.U8) :
    decodeHead (s2Bytes a ++ r) = some (code2 a, r) := by
  simpa [scalarBytes, code2] using decodeHead_scalar (code2 a) r

private theorem decodeHead_s3 (a : S3) (r : List Std.U8) :
    decodeHead (s3Bytes a ++ r) = some (code3 a, r) := by
  simpa [scalarBytes, code3] using decodeHead_scalar (code3 a) r

private theorem decodeHead_s4 (a : S4) (r : List Std.U8) :
    decodeHead (s4Bytes a ++ r) = some (code4 a, r) := by
  simpa [scalarBytes, code4] using decodeHead_scalar (code4 a) r

private theorem code1_inj {a b : S1} (h : code1 a = code1 b) : a = b := by
  unfold code1 at h; injection h

private theorem code2_inj {a b : S2} (h : code2 a = code2 b) : a = b := by
  unfold code2 at h; injection h with h; injection h

private theorem code3_inj {a b : S3} (h : code3 a = code3 b) : a = b := by
  unfold code3 at h
  exact Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))

private theorem code4_inj {a b : S4} (h : code4 a = code4 b) : a = b := by
  unfold code4 at h
  exact Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))

macro "head_mismatch" h:ident : tactic => `(tactic| (
  exfalso
  have hd := congrArg decodeHead $h
  simp only [Encoded.bytes] at hd
  simp only [decodeHead_s1, decodeHead_s2, decodeHead_s3, decodeHead_s4] at hd
  simp [code1, code2, code3, code4] at hd))

theorem Encoded.bytes_inj {n : Nat} (x : Encoded n) :
    ∀ y : Encoded n, Encoded.bytes x = Encoded.bytes y → x = y := by
  induction x with
  | nil =>
    intro y h
    cases y with
    | nil => rfl
  | one a rest ih =>
    intro y h
    cases y with
    | one b rest2 =>
      have hd := congrArg decodeHead h
      rw [show Encoded.bytes (.one a rest) = s1Bytes a ++ Encoded.bytes rest from rfl,
        show Encoded.bytes (.one b rest2) = s1Bytes b ++ Encoded.bytes rest2 from rfl,
        decodeHead_s1, decodeHead_s1] at hd
      simp only [Option.some.injEq, Prod.mk.injEq] at hd
      obtain ⟨hc, hr⟩ := hd
      have hab := code1_inj hc
      subst b
      have hrest := ih rest2 hr
      rw [hrest]
    | two b rest2 => head_mismatch h
    | three b rest2 => head_mismatch h
    | four b rest2 => head_mismatch h
  | two a rest ih =>
    intro y h
    cases y with
    | one b rest2 => head_mismatch h
    | two b rest2 =>
      have hd := congrArg decodeHead h
      rw [show Encoded.bytes (.two a rest) = s2Bytes a ++ Encoded.bytes rest from rfl,
        show Encoded.bytes (.two b rest2) = s2Bytes b ++ Encoded.bytes rest2 from rfl,
        decodeHead_s2, decodeHead_s2] at hd
      simp only [Option.some.injEq, Prod.mk.injEq] at hd
      obtain ⟨hc, hr⟩ := hd
      have hab := code2_inj hc
      subst b
      have hrest := ih rest2 hr
      rw [hrest]
    | three b rest2 => head_mismatch h
    | four b rest2 => head_mismatch h
  | three a rest ih =>
    intro y h
    cases y with
    | one b rest2 => head_mismatch h
    | two b rest2 => head_mismatch h
    | three b rest2 =>
      have hd := congrArg decodeHead h
      rw [show Encoded.bytes (.three a rest) = s3Bytes a ++ Encoded.bytes rest from rfl,
        show Encoded.bytes (.three b rest2) = s3Bytes b ++ Encoded.bytes rest2 from rfl,
        decodeHead_s3, decodeHead_s3] at hd
      simp only [Option.some.injEq, Prod.mk.injEq] at hd
      obtain ⟨hc, hr⟩ := hd
      have hab := code3_inj hc
      subst b
      have hrest := ih rest2 hr
      rw [hrest]
    | four b rest2 => head_mismatch h
  | four a rest ih =>
    intro y h
    cases y with
    | one b rest2 => head_mismatch h
    | two b rest2 => head_mismatch h
    | three b rest2 => head_mismatch h
    | four b rest2 =>
      have hd := congrArg decodeHead h
      rw [show Encoded.bytes (.four a rest) = s4Bytes a ++ Encoded.bytes rest from rfl,
        show Encoded.bytes (.four b rest2) = s4Bytes b ++ Encoded.bytes rest2 from rfl,
        decodeHead_s4, decodeHead_s4] at hd
      simp only [Option.some.injEq, Prod.mk.injEq] at hd
      obtain ⟨hc, hr⟩ := hd
      have hab := code4_inj hc
      subst b
      have hrest := ih rest2 hr
      rw [hrest]

theorem Encoded.bytes_cast {n m : Nat} (h : n = m) (x : Encoded n) :
    Encoded.bytes (h ▸ x) = Encoded.bytes x := by
  cases h
  rfl

theorem Encoded.bytes_surjective {u : List Std.U8} (valid : Utf8Valid u)
    (avoid : ∀ b ∈ u, AvoidByte b) :
    ∃ x : Encoded u.length, Encoded.bytes x = u := by
  revert avoid
  induction valid with
  | nil =>
    intro avoid
    exact ⟨.nil, rfl⟩
  | @cons unit rest head tail ih =>
    intro avoid
    have av_unit : ∀ b ∈ unit, AvoidByte b :=
      fun b hb => avoid b (List.mem_append.mpr (Or.inl hb))
    have av_rest : ∀ b ∈ rest, AvoidByte b :=
      fun b hb => avoid b (List.mem_append.mpr (Or.inr hb))
    obtain ⟨c, hc⟩ := scalarBytes_surjective unit head av_unit
    rcases c with a | a | a | a
    · have hu : unit = s1Bytes a := hc.symm
      rw [hu]
      obtain ⟨y, hy⟩ := ih av_rest
      have hlen : (s1Bytes a ++ rest).length = rest.length + 1 := by simp [s1Bytes]
      refine ⟨hlen.symm ▸ Encoded.one a y, ?_⟩
      calc Encoded.bytes (hlen.symm ▸ Encoded.one a y)
          = Encoded.bytes (Encoded.one a y) :=
            Encoded.bytes_cast (n := rest.length + 1)
              (m := (s1Bytes a ++ rest).length) hlen.symm (Encoded.one a y)
        _ = s1Bytes a ++ rest := by simp [Encoded.bytes, hy]
    · have hu : unit = s2Bytes a := hc.symm
      rw [hu]
      obtain ⟨y, hy⟩ := ih av_rest
      have hlen : (s2Bytes a ++ rest).length = rest.length + 2 := by
        rw [List.length_append, s2Bytes_length]; omega
      refine ⟨hlen.symm ▸ Encoded.two a y, ?_⟩
      calc Encoded.bytes (hlen.symm ▸ Encoded.two a y)
          = Encoded.bytes (Encoded.two a y) :=
            Encoded.bytes_cast (n := rest.length + 2)
              (m := (s2Bytes a ++ rest).length) hlen.symm (Encoded.two a y)
        _ = s2Bytes a ++ rest := by simp [Encoded.bytes, hy]
    · have hu : unit = s3Bytes a := hc.symm
      rw [hu]
      obtain ⟨y, hy⟩ := ih av_rest
      have hlen : (s3Bytes a ++ rest).length = rest.length + 3 := by
        rw [List.length_append, s3Bytes_length]; omega
      refine ⟨hlen.symm ▸ Encoded.three a y, ?_⟩
      calc Encoded.bytes (hlen.symm ▸ Encoded.three a y)
          = Encoded.bytes (Encoded.three a y) :=
            Encoded.bytes_cast (n := rest.length + 3)
              (m := (s3Bytes a ++ rest).length) hlen.symm (Encoded.three a y)
        _ = s3Bytes a ++ rest := by simp [Encoded.bytes, hy]
    · have hu : unit = s4Bytes a := hc.symm
      rw [hu]
      obtain ⟨y, hy⟩ := ih av_rest
      have hlen : (s4Bytes a ++ rest).length = rest.length + 4 := by
        rw [List.length_append, s4Bytes_length]; omega
      refine ⟨hlen.symm ▸ Encoded.four a y, ?_⟩
      calc Encoded.bytes (hlen.symm ▸ Encoded.four a y)
          = Encoded.bytes (Encoded.four a y) :=
            Encoded.bytes_cast (n := rest.length + 4)
              (m := (s4Bytes a ++ rest).length) hlen.symm (Encoded.four a y)
        _ = s4Bytes a ++ rest := by simp [Encoded.bytes, hy]

def AvoidList (n : Nat) :=
  {u : List Std.U8 // u.length = n ∧ Utf8Valid u ∧ ∀ b ∈ u, AvoidByte b}

def encodedToAvoid (n : Nat) : Encoded n → AvoidList n := fun x =>
  ⟨Encoded.bytes x, Encoded.bytes_length x,
    (Encoded.bytes_valid x).1, (Encoded.bytes_valid x).2⟩

theorem encodedToAvoid_injective (n : Nat) :
    Function.Injective (encodedToAvoid n) := by
  intro x y h
  exact Encoded.bytes_inj x y (congrArg Subtype.val h)

theorem encodedToAvoid_surjective (n : Nat) :
    Function.Surjective (encodedToAvoid n) := by
  rintro ⟨u, hlen, hval, hav⟩
  obtain ⟨x, hx⟩ := Encoded.bytes_surjective hval hav
  refine ⟨hlen ▸ x, ?_⟩
  apply Subtype.ext
  change Encoded.bytes (hlen ▸ x) = u
  rw [Encoded.bytes_cast (n := u.length) (m := n) hlen x]
  exact hx

noncomputable def avoidEquiv (n : Nat) : Encoded n ≃ AvoidList n :=
  Equiv.ofBijective (encodedToAvoid n)
    ⟨encodedToAvoid_injective n, encodedToAvoid_surjective n⟩

noncomputable instance instFintypeAvoidList (n : Nat) : Fintype (AvoidList n) :=
  Fintype.ofEquiv (Encoded n) (avoidEquiv n)

theorem avoidList_card (n : Nat) : Fintype.card (AvoidList n) = encCard n := by
  have h := Fintype.card_congr (avoidEquiv n)
  rw [encoded_card n] at h
  exact h.symm

def dotByte : Std.U8 := ⟨46, by decide⟩
def dashByte : Std.U8 := ⟨45, by decide⟩

def OpenIDCond (u : List Std.U8) : Prop :=
  u ≠ [] ∧ u ≠ [dotByte] ∧ u ≠ [dotByte, dotByte] ∧ u ≠ [dashByte] ∧
    ∀ b ∈ u, AvoidByte b

private theorem map_val_eq_one {u : List Std.U8} {v : Nat}
    (h : u.map UScalar.val = [v]) :
    ∃ a : Std.U8, u = [a] ∧ a.val = v := by
  have hlen : u.length = 1 := by
    have := congrArg List.length h
    simpa using this
  rcases u with _ | ⟨a, rest⟩
  · simp at hlen
  · rcases rest with _ | ⟨b, rest'⟩
    · simp only [List.map_cons, List.map_nil, List.cons.injEq, List.nil_eq] at h
      exact ⟨a, rfl, h.1⟩
    · simp at hlen

private theorem map_val_eq_two {u : List Std.U8} {v w : Nat}
    (h : u.map UScalar.val = [v, w]) :
    ∃ a b : Std.U8, u = [a, b] ∧ a.val = v ∧ b.val = w := by
  have hlen : u.length = 2 := by
    have := congrArg List.length h
    simpa using this
  rcases u with _ | ⟨a, rest⟩
  · simp at hlen
  · rcases rest with _ | ⟨b, rest'⟩
    · simp at hlen
    · rcases rest' with _ | ⟨c, rest''⟩
      · simp only [List.map_cons, List.map_nil, List.cons.injEq, List.nil_eq] at h
        exact ⟨a, b, rfl, h.1, h.2.1⟩
      · simp at hlen

theorem segment_iff_cond {u : List Std.U8} :
    Segment u ↔ OpenIDCond u := by
  unfold Segment OpenIDCond AvoidByte
  constructor
  · rintro ⟨ne, h1, h2, h3, hb⟩
    refine ⟨ne, ?_, ?_, ?_, hb⟩
    · intro hu
      apply h1
      rw [hu]
      rfl
    · intro hu
      apply h2
      rw [hu]
      rfl
    · intro hu
      apply h3
      rw [hu]
      rfl
  · rintro ⟨ne, h1, h2, h3, hb⟩
    refine ⟨ne, ?_, ?_, ?_, hb⟩
    · intro hm
      obtain ⟨a, rfl, ha⟩ := map_val_eq_one hm
      apply h1
      have ha' : a = dotByte := UScalar.val_inj (by simpa [dotByte] using ha)
      rw [ha']
    · intro hm
      obtain ⟨a, b, rfl, ha, hb'⟩ := map_val_eq_two hm
      apply h2
      have ha' : a = dotByte := UScalar.val_inj (by simpa [dotByte] using ha)
      have hb'' : b = dotByte := UScalar.val_inj (by simpa [dotByte] using hb')
      rw [ha', hb'']
    · intro hm
      obtain ⟨a, rfl, ha⟩ := map_val_eq_one hm
      apply h3
      have ha' : a = dashByte := UScalar.val_inj (by simpa [dashByte] using ha)
      rw [ha']

def OpenIDList (n : Nat) := {u : List Std.U8 // u.length = n ∧ OpenID u}

noncomputable def openIDEquiv (n : Nat) : OpenIDList n ≃ {w : AvoidList n // OpenIDCond w.val} where
  toFun v :=
    ⟨⟨v.val, v.2.1, v.2.2.2, (segment_iff_cond.mp v.2.2.1).2.2.2.2⟩,
      (segment_iff_cond.mp v.2.2.1).1,
      (segment_iff_cond.mp v.2.2.1).2.1,
      (segment_iff_cond.mp v.2.2.1).2.2.1,
      (segment_iff_cond.mp v.2.2.1).2.2.2.1,
      (segment_iff_cond.mp v.2.2.1).2.2.2.2⟩
  invFun w :=
    ⟨w.val.val, w.val.2.1,
      segment_iff_cond.mpr w.2, w.val.2.2.1⟩
  left_inv v := by
    apply Subtype.ext; rfl
  right_inv w := by
    apply Subtype.ext; apply Subtype.ext; rfl

noncomputable instance instFintypeOpenIDList (n : Nat) : Fintype (OpenIDList n) := by
  classical
  exact Fintype.ofEquiv {w : AvoidList n // OpenIDCond w.val} (openIDEquiv n).symm

theorem openIDCond_of_ge3 {u : List Std.U8} (hlen : 3 ≤ u.length)
    (hav : ∀ b ∈ u, AvoidByte b) : OpenIDCond u := by
  refine ⟨?_, ?_, ?_, ?_, hav⟩
  · intro h; subst h; simp at hlen
  · intro h; subst h; simp at hlen
  · intro h; subst h; simp at hlen
  · intro h; subst h; simp at hlen

theorem openID_card_ge3 (n : Nat) (h3 : 3 ≤ n) :
    Fintype.card (OpenIDList n) = encCard n := by
  classical
  have hEq : Fintype.card (OpenIDList n) =
      Fintype.card {w : AvoidList n // OpenIDCond w.val} :=
    Fintype.card_congr (openIDEquiv n)
  rw [hEq]
  have hall : ∀ w : AvoidList n, OpenIDCond w.val := fun w =>
    openIDCond_of_ge3 (by rw [w.2.1]; exact h3) w.2.2.2
  have hcard : Fintype.card {w : AvoidList n // OpenIDCond w.val} =
      Fintype.card (AvoidList n) := by
    have e : {w : AvoidList n // OpenIDCond w.val} ≃ AvoidList n :=
      { toFun := Subtype.val
        invFun := fun w => ⟨w, hall w⟩
        left_inv := by intro w; rfl
        right_inv := by intro w; rfl }
    exact Fintype.card_congr e
  rw [hcard, avoidList_card n]

private theorem cond_one_iff (w : AvoidList 1) :
    OpenIDCond w.val ↔ w.val ≠ [dotByte] ∧ w.val ≠ [dashByte] := by
  unfold OpenIDCond
  constructor
  · rintro ⟨_, h1, _, h3, _⟩
    exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩
    refine ⟨?_, h1, ?_, h3, w.2.2.2⟩
    · intro he
      have hlen := w.2.1
      rw [he] at hlen
      simp at hlen
    · intro he
      have hlen := w.2.1
      rw [he] at hlen
      simp at hlen

private theorem cond_two_iff (w : AvoidList 2) :
    OpenIDCond w.val ↔ w.val ≠ [dotByte, dotByte] := by
  unfold OpenIDCond
  constructor
  · rintro ⟨_, _, h2, _, _⟩
    exact h2
  · intro h2
    refine ⟨?_, ?_, h2, ?_, w.2.2.2⟩
    · intro he
      have hlen := w.2.1
      rw [he] at hlen
      simp at hlen
    · intro he
      have hlen := w.2.1
      rw [he] at hlen
      simp at hlen
    · intro he
      have hlen := w.2.1
      rw [he] at hlen
      simp at hlen

private def dotElem : AvoidList 1 :=
  ⟨[dotByte], rfl, .cons (.ascii (by decide)) .nil, by
    intro b hb
    rw [List.mem_singleton] at hb
    subst b
    unfold AvoidByte dotByte
    decide⟩

private def dashElem : AvoidList 1 :=
  ⟨[dashByte], rfl, .cons (.ascii (by decide)) .nil, by
    intro b hb
    rw [List.mem_singleton] at hb
    subst b
    unfold AvoidByte dashByte
    decide⟩

private def dotdotElem : AvoidList 2 :=
  ⟨[dotByte, dotByte], rfl,
    .cons (.ascii (by decide)) (.cons (.ascii (by decide)) .nil), by
    intro b hb
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl <;> unfold AvoidByte dotByte <;> decide⟩

private theorem dotElem_not_cond : ¬ OpenIDCond dotElem.val := by
  rw [cond_one_iff]
  intro h
  exact h.1 rfl

private theorem dashElem_not_cond : ¬ OpenIDCond dashElem.val := by
  rw [cond_one_iff]
  intro h
  exact h.2 rfl

private theorem dotdotElem_not_cond : ¬ OpenIDCond dotdotElem.val := by
  rw [cond_two_iff]
  intro h
  exact h rfl

private theorem dotElem_val : dotElem.val = [dotByte] := rfl
private theorem dashElem_val : dashElem.val = [dashByte] := rfl
private theorem dotdotElem_val : dotdotElem.val = [dotByte, dotByte] := rfl

private theorem dashByte_ne_dot : dashByte ≠ dotByte := by
  intro h
  have hv := congrArg (fun b : Std.U8 => b.val) h
  simp only [dashByte, dotByte] at hv
  omega

private noncomputable def compOneTo (w : {w : AvoidList 1 // ¬ OpenIDCond w.val}) : Bool :=
  if w.val.val = [dotByte] then false else true

private noncomputable def compOneInv : Bool → {w : AvoidList 1 // ¬ OpenIDCond w.val}
  | false => ⟨dotElem, dotElem_not_cond⟩
  | true => ⟨dashElem, dashElem_not_cond⟩

private noncomputable def compOneEquiv :
    {w : AvoidList 1 // ¬ OpenIDCond w.val} ≃ Bool where
  toFun := compOneTo
  invFun := compOneInv
  left_inv w := by
    by_cases hdot : w.val.val = [dotByte]
    · have hw : w.val = dotElem := Subtype.ext hdot
      apply Subtype.ext
      show (compOneInv (compOneTo w)).val = w.val
      unfold compOneTo compOneInv
      rw [ite_eq_left hdot]
      simp only [Bool.false_eq_true, ite_false]
      rw [hw]
    · have hdash : w.val.val = [dashByte] := by
        by_contra hne
        exact w.2 ((cond_one_iff w.val).mpr ⟨hdot, hne⟩)
      have hw : w.val = dashElem := Subtype.ext hdash
      apply Subtype.ext
      show (compOneInv (compOneTo w)).val = w.val
      unfold compOneTo compOneInv
      rw [ite_eq_right hdot]
      simp only [ite_true]
      rw [hw]
  right_inv b := by
    cases b
    · show compOneTo (compOneInv false) = false
      simp [compOneTo, compOneInv, dotElem_val]
    · show compOneTo (compOneInv true) = true
      have hne : dashElem.val ≠ [dotByte] := by
        intro h
        rw [dashElem_val] at h
        injection h with h'
        exact dashByte_ne_dot h'
      simp [compOneTo, compOneInv, hne]

private noncomputable def compTwoTo
    (_ : {w : AvoidList 2 // ¬ OpenIDCond w.val}) : Unit := ()

private noncomputable def compTwoInv : Unit → {w : AvoidList 2 // ¬ OpenIDCond w.val}
  | () => ⟨dotdotElem, dotdotElem_not_cond⟩

private noncomputable def compTwoEquiv :
    {w : AvoidList 2 // ¬ OpenIDCond w.val} ≃ Unit where
  toFun := compTwoTo
  invFun := compTwoInv
  left_inv w := by
    have heq : w.val.val = [dotByte, dotByte] := by
      by_contra hne
      exact w.2 ((cond_two_iff w.val).mpr hne)
    apply Subtype.ext
    apply Subtype.ext
    show (dotdotElem.val) = w.val.val
    rw [dotdotElem_val]
    exact heq.symm
  right_inv _ := rfl

theorem openID_card_one : Fintype.card (OpenIDList 1) = 123 := by
  classical
  have heq : Fintype.card (OpenIDList 1) =
      Fintype.card {w : AvoidList 1 // OpenIDCond w.val} :=
    Fintype.card_congr (openIDEquiv 1)
  rw [heq]
  have hcompl := Fintype.card_subtype_compl
    (α := AvoidList 1) (p := fun w => OpenIDCond w.val)
  have hcc : Fintype.card {w : AvoidList 1 // ¬ OpenIDCond w.val} = 2 := by
    calc Fintype.card {w : AvoidList 1 // ¬ OpenIDCond w.val}
        = Fintype.card Bool := Fintype.card_congr compOneEquiv
      _ = 2 := by simp
  have hle := Fintype.card_subtype_le
    (α := AvoidList 1) (p := fun w => OpenIDCond w.val)
  have hcard : Fintype.card (AvoidList 1) = 125 := by
    rw [avoidList_card]; rfl
  omega

theorem openID_card_two : Fintype.card (OpenIDList 2) = 17544 := by
  classical
  have heq : Fintype.card (OpenIDList 2) =
      Fintype.card {w : AvoidList 2 // OpenIDCond w.val} :=
    Fintype.card_congr (openIDEquiv 2)
  rw [heq]
  have hcompl := Fintype.card_subtype_compl
    (α := AvoidList 2) (p := fun w => OpenIDCond w.val)
  have hcc : Fintype.card {w : AvoidList 2 // ¬ OpenIDCond w.val} = 1 := by
    calc Fintype.card {w : AvoidList 2 // ¬ OpenIDCond w.val}
        = Fintype.card Unit := Fintype.card_congr compTwoEquiv
      _ = 1 := by simp
  have hle := Fintype.card_subtype_le
    (α := AvoidList 2) (p := fun w => OpenIDCond w.val)
  have hcard : Fintype.card (AvoidList 2) = 17545 := by
    rw [avoidList_card]; rfl
  omega
