module
public import AuthzProof.Lookup

/-! §4.2. Operation and collection spellings use a lower-case initial,
resource nouns an upper-case one. Both tails are ASCII alphanumeric. -/
@[expose] public section
open Aeneas.Bounded authz core.slice.iter
namespace AuthzProof.Authoring

def AsciiLower (b : Std.U8) : Prop := 97 ≤ b.val ∧ b.val ≤ 122

def AsciiAlnum (b : Std.U8) : Prop :=
  AsciiLower b ∨ (65 ≤ b.val ∧ b.val ≤ 90) ∨ (48 ≤ b.val ∧ b.val ≤ 57)

/-- §4.2's ASCII `[a-z][A-Za-z0-9]*`, even on byte arrays that are not UTF-8. -/
def LowerCamel (label : Str) : Prop :=
  match label.bytes.val with
  | [] => False
  | first :: rest => AsciiLower first ∧ ∀ b ∈ rest, AsciiAlnum b

private theorem u8_le (a b : Std.U8) : a ≤ b ↔ a.val ≤ b.val := Iff.rfl

private theorem alnum_scan (bytes : List Std.U8) :
    ∃ b, descriptor.geometry.lower_camel_loop ⟨bytes⟩ = .ok b ∧
      (b = true ↔ ∀ x ∈ bytes, AsciiAlnum x) := by
  apply Scan.all descriptor.geometry.lower_camel_loop.body AsciiAlnum rfl _ bytes
  intro x rest
  simp only [descriptor.geometry.lower_camel_loop.body, IteratorSliceIter.next_cons, bind_ok,
    u8_le, Bool.false_eq_true, ite_false, ite_true]
  repeat' (first | (simp_all [AsciiAlnum, AsciiLower] <;> omega) | split)

theorem lower_camel_total (label : Str) :
    ∃ b, descriptor.geometry.lower_camel label = .ok b ∧ (b = true ↔ LowerCamel label) := by
  obtain ⟨@⟨bytes, fits, view⟩⟩ := label
  cases Subsingleton.elim view (instReverseView bytes)
  cases bytes with
  | nil => exact ⟨false, rfl, by simp [LowerCamel]⟩
  | cons first rest =>
    let label : Str := ⟨⟨first :: rest, fits⟩⟩
    have head : Slice.index_usize label.bytes ⟨0, by decide⟩ = .ok first :=
      Slice.index_usize_of_lt label.bytes _ (by simp [label])
    obtain ⟨b, scan, spec⟩ := alnum_scan (first :: rest)
    change ∃ b, descriptor.geometry.lower_camel label = .ok b ∧ (b = true ↔ LowerCamel label)
    have run : descriptor.geometry.lower_camel label =
        if 97 ≤ first.val ∧ first.val ≤ 122 then .ok b else .ok false := by
      simp only [descriptor.geometry.lower_camel, core.str.Str.as_bytes_eq_ok, core.slice.Slice.is_empty, bind_ok,
        List.isEmpty_cons, Bool.false_eq_true, ite_false, head, u8_le, ite_true,
        core.slice.iter.into_iter_eq_ok, show label.bytes.val = first :: rest from rfl, scan]
      by_cases lo : 97 ≤ first.val <;> by_cases hi : first.val ≤ 122 <;> simp [lo, hi]
    by_cases good : AsciiLower first
    · have headOK : 97 ≤ first.val ∧ first.val ≤ 122 := good
      refine ⟨b, run.trans (ite_eq_left headOK), ?_⟩
      have alnum : AsciiAlnum first := .inl good
      simpa [LowerCamel, label, good, alnum] using spec
    · have headBad : ¬ (97 ≤ first.val ∧ first.val ≤ 122) := good
      exact ⟨false, run.trans (ite_eq_right headBad),
        by simp [LowerCamel, label, good]⟩

theorem bool_result_iff {run : Result Bool} {p : Prop}
    (total : ∃ b, run = .ok b ∧ (b = true ↔ p)) (b : Bool) :
    run = .ok b ↔ (b = true ↔ p) := by
  obtain ⟨actual, exec, spec⟩ := total
  cases actual <;> cases b <;> simp_all

theorem lower_camel_iff (label : Str) (b : Bool) :
    descriptor.geometry.lower_camel label = .ok b ↔ (b = true ↔ LowerCamel label) :=
  bool_result_iff (lower_camel_total label) b

end AuthzProof.Authoring
namespace AuthzProof.Ceiling

def AsciiUpper (b : Std.U8) : Prop := 65 ≤ b.val ∧ b.val ≤ 90

def AsciiAlnum (b : Std.U8) : Prop :=
  AsciiUpper b ∨ (97 ≤ b.val ∧ b.val ≤ 122) ∨ (48 ≤ b.val ∧ b.val ≤ 57)

/-- The ASCII resource noun grammar `[A-Z][a-zA-Z0-9]*`. -/
def Title : List Std.U8 → Prop
  | [] => False
  | b :: rest => AsciiUpper b ∧ ∀ x ∈ rest, AsciiAlnum x

private theorem u8_le (a b : Std.U8) : a ≤ b ↔ a.val ≤ b.val := Iff.rfl

private theorem alnum_scan (bytes : List Std.U8) :
    ∃ b, descriptor.geometry.type_noun_loop ⟨bytes⟩ = .ok b ∧
      (b = true ↔ ∀ x ∈ bytes, AsciiAlnum x) := by
  apply Scan.all descriptor.geometry.type_noun_loop.body AsciiAlnum rfl _ bytes
  intro x rest
  simp only [descriptor.geometry.type_noun_loop.body, IteratorSliceIter.next_cons, bind_ok,
    u8_le, Bool.false_eq_true, ite_false, ite_true]
  repeat' (first | (simp_all [AsciiAlnum, AsciiUpper] <;> omega) | split)

theorem type_noun (bytes : Slice Std.U8) :
    ∃ b, descriptor.geometry.type_noun bytes = .ok b ∧ (b = true ↔ Title bytes.val) := by
  obtain @⟨xs, fits, view⟩ := bytes
  cases Subsingleton.elim view (instReverseView xs)
  cases xs with
  | nil => exact ⟨false, rfl, by simp [Title]⟩
  | cons first rest =>
    let input : Slice Std.U8 := ⟨first :: rest, fits⟩
    have head : Slice.index_usize input ⟨0, by decide⟩ = .ok first :=
      Slice.index_usize_of_lt input _ (by simp [input])
    obtain ⟨b, scan, spec⟩ := alnum_scan (first :: rest)
    change ∃ b, descriptor.geometry.type_noun input = .ok b ∧ (b = true ↔ Title input.val)
    have run : descriptor.geometry.type_noun input =
        if 65 ≤ first.val ∧ first.val ≤ 90 then .ok b else .ok false := by
      simp only [descriptor.geometry.type_noun, core.slice.Slice.is_empty, bind_ok,
        List.isEmpty_cons, Bool.false_eq_true, ite_false, head, u8_le, ite_true,
        into_iter_eq_ok, show input.val = first :: rest from rfl, scan]
      by_cases lo : 65 ≤ first.val <;> by_cases hi : first.val ≤ 90 <;> simp [lo, hi]
    by_cases good : AsciiUpper first
    · refine ⟨b, run.trans (ite_eq_left good), ?_⟩
      have alnum : AsciiAlnum first := .inl good
      simpa [Title, input, good, alnum] using spec
    · exact ⟨false, run.trans (ite_eq_right good), by simp [Title, input, good]⟩

end AuthzProof.Ceiling
