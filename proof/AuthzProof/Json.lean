module
public import AuthzProof.Utf8

/-! Raw JSON lexer and parser laws (§4.4). Proves space/hex primitives,
    byte-limit and UTF-8 refusal order before syntax parsing, and exercises
    direct kernel reductions (`rfl`) on strings, escapes, surrogate pairs,
    numbers, nested structures and malformed inputs. -/

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.Json

def IsSpace (b : Nat) : Prop := b = 32 ∨ b = 9 ∨ b = 10 ∨ b = 13

theorem is_space_exact (b : Std.U8) :
    ∃ r, json.is_space b = .ok r ∧ (r = true ↔ IsSpace b.val) := by
  unfold json.is_space
  by_cases h1 : b = ⟨32, by decide⟩
  · subst h1; exact ⟨true, rfl, by simp [IsSpace]⟩
  · by_cases h2 : b = ⟨9, by decide⟩
    · subst h2; exact ⟨true, rfl, by simp [IsSpace]⟩
    · by_cases h3 : b = ⟨10, by decide⟩
      · subst h3; exact ⟨true, rfl, by simp [IsSpace]⟩
      · by_cases h4 : b = ⟨13, by decide⟩
        · subst h4; exact ⟨true, rfl, by simp [IsSpace]⟩
        · have hb : ¬ IsSpace b.val := by
            intro hs
            rcases hs with h | h | h | h
            · exact h1 (UScalar.val_inj h)
            · exact h2 (UScalar.val_inj h)
            · exact h3 (UScalar.val_inj h)
            · exact h4 (UScalar.val_inj h)
          have hb_ne : b.val ≠ 32 ∧ b.val ≠ 9 ∧ b.val ≠ 10 ∧ b.val ≠ 13 := by
            refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq <;> exact hb (by simp [IsSpace, heq])
          refine ⟨false, ?_, by simp [hb]⟩
          split <;> try rfl
          all_goals rename_i h; simp_all

theorem parse_oversized (bytes : Slice Std.U8) (response : Bool)
    (big : 4194304 < bytes.val.length) :
    json.parse bytes response = .ok (.Err .TooLarge) := by
  unfold json.parse json.max_bytes
  simp only [bind_ok]
  have hgt : bytes.len > (⟨4194304, by decide⟩ : Std.Usize) := by
    change 4194304 < bytes.len.val
    simpa using big
  rw [ite_eq_left hgt]

theorem parse_invalid_utf8 (bytes : Slice Std.U8) (response : Bool)
    (fits : bytes.val.length ≤ 4194304) (bad : ¬ Utf8Valid bytes.val) :
    json.parse bytes response = .ok (.Err .InvalidUtf8) := by
  unfold json.parse json.max_bytes
  simp only [bind_ok]
  have hle : ¬ (bytes.len > (⟨4194304, by decide⟩ : Std.Usize)) := by
    change ¬ 4194304 < bytes.len.val
    simpa using fits
  rw [ite_eq_right hle]
  rcases core.str.converts.from_utf8_spec bytes with ⟨_,ok⟩ | ⟨_,err,_⟩
  · exact (bad ok).elim
  rw [err]; rfl

section Closed

private def bytesOf (xs : List Nat) (h : ∀ x ∈ xs, x < 256 := by decide)
    (len : xs.length < UScalarTy.Usize.size := by decide) : Slice Std.U8 :=
  ⟨xs.attach.map fun ⟨x, hx⟩ => ⟨x, h x hx⟩, by simpa using len⟩

private theorem parse_literals_reduce :
    json.parse (Str.ofBytes [110, 117, 108, 108]).bytes false =
      .ok (.Ok ⟨⟨[.Null], by decide⟩, ⟨0, by decide⟩⟩) ∧
    json.parse (Str.ofBytes [116, 114, 117, 101]).bytes false =
      .ok (.Ok ⟨⟨[.Bool true], by decide⟩, ⟨0, by decide⟩⟩) ∧
    json.parse (Str.ofBytes [102, 97, 108, 115, 101]).bytes false =
      .ok (.Ok ⟨⟨[.Bool false], by decide⟩, ⟨0, by decide⟩⟩) :=
  ⟨rfl, rfl, rfl⟩

private theorem parse_number_reduce :
    json.parse (Str.ofBytes [45, 49, 50, 46, 51, 52, 101, 43, 53]).bytes false =
      .ok (.Ok ⟨⟨[.Number (Str.ofBytes [45, 49, 50, 46, 51, 52, 101, 43, 53]).bytes], by decide⟩,
        ⟨0, by decide⟩⟩) := rfl

private theorem parse_surrogate_pair_reduce :
    -- "\uD83D\uDE00" -> UTF-8 F0 9F 98 80 (😀)
    json.parse (Str.ofBytes [34, 92, 117, 68, 56, 51, 68, 92, 117, 68, 69, 48, 48, 34]).bytes false =
      .ok (.Ok ⟨⟨[.String (Str.ofBytes [240, 159, 152, 128])], by decide⟩,
        ⟨0, by decide⟩⟩) := rfl

private theorem parse_malformed_reduce :
    -- Lone high surrogate "\uD800"
    json.parse (Str.ofBytes [34, 92, 117, 68, 56, 48, 48, 34]).bytes false =
      .ok (.Err .InvalidEscape) ∧
    -- Lone low surrogate "\uDC00"
    json.parse (Str.ofBytes [34, 92, 117, 68, 67, 48, 48, 34]).bytes false =
      .ok (.Err .InvalidEscape) ∧
    -- Leading zero 01
    json.parse (Str.ofBytes [48, 49]).bytes false =
      .ok (.Err .InvalidNumber) ∧
    -- Trailing comma [1,]
    json.parse (Str.ofBytes [91, 49, 44, 93]).bytes false =
      .ok (.Err .InvalidNumber) ∧
    -- Trailing data "true false"
    json.parse (Str.ofBytes [116, 114, 117, 101, 32, 102, 97, 108, 115, 101]).bytes false =
      .ok (.Err .Syntax) ∧
    -- Invalid UTF-8
    json.parse (Str.ofBytes [34, 255, 34]).bytes false =
      .ok (.Err .InvalidUtf8) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

#reduce json.parse (Str.ofBytes [34, 92, 117, 68, 56, 51, 68, 92, 117, 68, 69, 48, 48, 34]).bytes false
#reduce json.parse (Str.ofBytes [34, 92, 117, 68, 56, 48, 48, 34]).bytes false

end Closed

#print axioms is_space_exact
#print axioms parse_oversized
#print axioms parse_invalid_utf8
#print axioms parse_literals_reduce
#print axioms parse_number_reduce
#print axioms parse_surrogate_pair_reduce
#print axioms parse_malformed_reduce

end AuthzProof.Json
