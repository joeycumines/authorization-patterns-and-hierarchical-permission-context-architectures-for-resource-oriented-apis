module
public import AuthzProof.Fixed
public import AuthzProof.Varint

/-! A protobuf field consumes a tag and exactly one payload. The relation
    uses list positions, not slice indices from the implementation. It does
    not discard unknown fields or conflate the two delimiter kinds. -/

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.Field
open Varint (Spelling Bytes)

abbrev PayloadResult := core.result.Result (Nat × wire.Value) wire.Error
abbrev Decoded := core.result.Result (Std.Usize × wire.Field) wire.Error

inductive Payload (xs : Bytes) : Nat → PayloadResult → Prop
  | word {v : Std.U64} (spelling : Spelling 0 xs (.Ok (k, v.val))) :
      Payload xs 0 (.Ok (k, .Varint v))
  | low64 {v : Std.U64} (fits : 8 ≤ xs.length) (digits : Fixed.Little (xs.take 8) v.val) :
      Payload xs 1 (.Ok (8, .Fixed64 v))
  | bytes {v : Slice Std.U8} (spelling : Spelling 0 xs (.Ok (k, n)))
      (fits : k + n ≤ xs.length) (content : v.val = (xs.drop k).take n) :
      Payload xs 2 (.Ok (k + n, .Bytes v))
  | start : Payload xs 3 (.Ok (0, .Start))
  | stop : Payload xs 4 (.Ok (0, .End))
  | low32 {v : Std.U32} (fits : 4 ≤ xs.length) (digits : Fixed.Little (xs.take 4) v.val) :
      Payload xs 5 (.Ok (4, .Fixed32 v))
  | malformed (kind : t = 0 ∨ t = 2) (bad : Spelling 0 xs (.Err reason)) :
      Payload xs t (.Err reason)
  | truncated64 (short : xs.length < 8) : Payload xs 1 (.Err .Truncated)
  | truncated32 (short : xs.length < 4) : Payload xs 5 (.Err .Truncated)
  | truncatedBytes (spelling : Spelling 0 xs (.Ok (k, n))) (short : xs.length < k + n) :
      Payload xs 2 (.Err .Truncated)
  | invalid (unused : 6 ≤ t) : Payload xs t (.Err .InvalidTag)

theorem Payload.fits {xs t n v} (h : Payload xs t (.Ok (n, v))) : n ≤ xs.length := by
  cases h with
  | word spelling => exact (spelling.consumption (by decide)).2.1
  | start | stop => exact Nat.zero_le _
  | _ => assumption

theorem Payload.unique {xs t r s} (a : Payload xs t r) (b : Payload xs t s) : r = s := by
  cases a <;> cases b <;> try rfl
  all_goals try omega
  all_goals grind [Spelling.unique, Fixed.Little.unique, UScalar.val_inj, Slice.val_inj]

def Header (width tag : Nat) : Prop := width ≤ 5 ∧ 8 ≤ tag ∧ tag < 2 ^ 32

/-- The two public-to-the-crate primitives used for both application and
    descriptor input. A tag may still have an unsupported payload encoding. -/
inductive Tag (xs : Bytes) : Varint.Decoded → Prop
  | malformed (bad : Spelling 0 xs (.Err e)) : Tag xs (.Err e)
  | invalid (spelling : Spelling 0 xs (.Ok (k, tag))) (bad : ¬ Header k tag) :
      Tag xs (.Err .InvalidTag)
  | valid {k : Std.Usize} {tag : Std.U64} (spelling : Spelling 0 xs (.Ok (k.val, tag.val)))
      (header : Header k.val tag.val) : Tag xs (.Ok (k, tag))

abbrev SizeResult := core.result.Result (Std.Usize × Std.Usize) wire.Error

inductive Length (xs : Bytes) : SizeResult → Prop
  | malformed (bad : Spelling 0 xs (.Err e)) : Length xs (.Err e)
  | truncated (spelling : Spelling 0 xs (.Ok (k, n))) (short : xs.length < k + n) :
      Length xs (.Err .Truncated)
  | valid {k n : Std.Usize} (spelling : Spelling 0 xs (.Ok (k.val, n.val)))
      (room : k.val + n.val ≤ xs.length) : Length xs (.Ok (k, n))

theorem Tag.unique {xs a b} (x : Tag xs a) (y : Tag xs b) : a = b := by
  cases x <;> cases y <;> first | rfl | grind [Spelling.unique, UScalar.val_inj]

theorem Length.unique {xs a b} (x : Length xs a) (y : Length xs b) : a = b := by
  cases x <;> cases y <;> first | rfl | grind [Spelling.unique, UScalar.val_inj]

inductive Meaning (xs : Bytes) : Decoded → Prop
  | malformed (h : Spelling 0 xs (.Err reason)) : Meaning xs (.Err reason)
  | invalid (spelling : Spelling 0 xs (.Ok (k, tag))) (bad : ¬ Header k tag) :
      Meaning xs (.Err .InvalidTag)
  | missing (spelling : Spelling 0 xs (.Ok (k, tag))) (valid : Header k tag)
      (body : Payload (xs.drop k) (tag % 8) (.Err reason)) : Meaning xs (.Err reason)
  | success {width : Std.Usize} {number : Std.U32}
      (spelling : Spelling 0 xs (.Ok (k, tag))) (valid : Header k tag)
      (body : Payload (xs.drop k) (tag % 8) (.Ok (n, value)))
      (len : width.val = k + n) (field : number.val = tag / 8) :
      Meaning xs (.Ok (width, ⟨number, value⟩))

theorem Meaning.consumption {xs width field} (h : Meaning xs (.Ok (width, field))) :
    0 < width.val ∧ width.val ≤ xs.length := by
  cases h with
  | success word _ body _ _ =>
    have size := body.fits
    rw [List.length_drop] at size
    have := word.consumption (by decide)
    omega

theorem Meaning.unique {xs r s} (a : Meaning xs r) (b : Meaning xs s) : r = s := by
  cases a <;> cases b <;> try rfl
  all_goals grind [Spelling.unique, Payload.unique, UScalar.val_inj]

private theorem split_at (input : Slice Std.U8) (n : Std.Usize) (h : n.val ≤ input.val.length) :
    ∃ front rest, core.slice.Slice.split_at input n = .ok (front, rest) ∧
      front.val = input.val.take n.val ∧ rest.val = input.val.drop n.val := by
  rw [core.slice.Slice.split_at, dite_eq_left (show n.val ≤ input.len.val by simpa using h)]
  exact ⟨_, _, rfl, rfl, suffix_eq_drop _ _⟩

private theorem room (input : Slice Std.U8) (a b : Std.Usize)
    (h : b.val ≤ (input.val.drop a.val).length) (ha : a.val ≤ input.val.length) :
    ∃ total : Std.Usize, a + b = Result.ok total ∧ total.val = a.val + b.val := by
  rw [List.length_drop] at h
  have fit := input.bound
  exact ⟨_, UScalar.add_of_lt a b (by omega), rfl⟩

private theorem payload_width (input rest : Slice Std.U8) (k tag : Std.Usize)
    (hk : k.val ≤ input.val.length) (hr : rest.val = input.val.drop k.val)
    (fits : tag.val ≤ rest.val.length) :
    ∃ total : Std.Usize, k + tag = Result.ok total ∧ total.val = k.val + tag.val :=
  room input k tag (hr ▸ fits) hk

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem tag_total (input : Slice Std.U8) :
    ∃ answer, wire.tag input = .ok answer ∧ Tag input.val answer := by
  obtain ⟨head, hhead, hs⟩ := Varint.total input
  unfold wire.tag
  rw [hhead]
  match head with
  | .Err e => exact ⟨.Err e, rfl, .malformed hs⟩
  | .Ok (k, tag) =>
    change Spelling 0 input.val (.Ok (k.val, tag.val)) at hs
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch, lift]
    by_cases long : k > (⟨5, by decide⟩ : Std.Usize)
    · rw [ite_eq_left long]
      exact ⟨_, rfl, .invalid hs (fun h => Nat.not_lt_of_ge h.1 long)⟩
    rw [ite_eq_right long]
    by_cases zero : tag < (⟨8, by decide⟩ : Std.U64)
    · rw [ite_eq_left zero]
      exact ⟨_, rfl, .invalid hs (fun h => Nat.not_lt_of_ge h.2.1 zero)⟩
    rw [ite_eq_right zero]
    by_cases big : tag > UScalar.cast .U64 core.num.U32.MAX
    · rw [ite_eq_left big]
      change 4294967295 < tag.val at big
      exact ⟨_, rfl, .invalid hs (by unfold Header; omega)⟩
    rw [ite_eq_right big]
    change ¬ 4294967295 < tag.val at big
    have header : Header k.val tag.val :=
      ⟨Nat.le_of_not_gt long, Nat.le_of_not_gt zero, by omega⟩
    exact ⟨.Ok (k, tag), rfl, .valid hs header⟩

theorem length_total (input : Slice Std.U8) :
    ∃ answer, wire.length input = .ok answer ∧ Length input.val answer := by
  obtain ⟨head, read, hs⟩ := Varint.total input
  rw [wire.length, read]
  match head with
  | .Err e => exact ⟨.Err e, rfl, .malformed hs⟩
  | .Ok (k, len) =>
    change Spelling 0 input.val (.Ok (k.val, len.val)) at hs
    have hk := (hs.consumption (by decide)).2.1
    let remaining : Std.Usize := ⟨input.val.length - k.val, Nat.lt_of_le_of_lt
      (Nat.sub_le ..) input.bound⟩
    have sub : input.len - k = Result.ok remaining := by
      apply UScalar.sub_eq_ok_iff.mpr
      simp [remaining, hk]
    have count : (UScalar.cast .U64 remaining).val = input.val.length - k.val :=
      UScalar.cast_val_of_bits_le remaining (by decide)
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch, sub, lift]
    by_cases short : len > UScalar.cast .U64 remaining
    · rw [ite_eq_left short]
      change _ < len.val at short
      exact ⟨.Err .Truncated, rfl, .truncated hs (by omega)⟩
    rw [ite_eq_right short]
    have fits := Nat.le_of_not_gt (show ¬ (UScalar.cast .U64 remaining).val < len.val from short)
    have cast : (UScalar.cast .Usize len).val = len.val := UScalar.cast_val_of_bits_le len (by decide)
    exact ⟨.Ok (k, UScalar.cast .Usize len), rfl, .valid (by rw [cast]; exact hs) (by omega)⟩

theorem tag_iff (input : Slice Std.U8) (r : Varint.Decoded) :
    wire.tag input = .ok r ↔ Tag input.val r := by
  obtain ⟨_, eq, spec⟩ := tag_total input
  rw [eq, Result.ok.injEq]
  exact ⟨fun h => h ▸ spec, spec.unique⟩

theorem length_iff (input : Slice Std.U8) (r : SizeResult) :
    wire.length input = .ok r ↔ Length input.val r := by
  obtain ⟨_, eq, spec⟩ := length_total input
  rw [eq, Result.ok.injEq]
  exact ⟨fun h => h ▸ spec, spec.unique⟩

theorem total (input : Slice Std.U8) :
    ∃ answer, wire.field input = .ok answer ∧ Meaning input.val answer := by
  obtain ⟨head, hhead, parsed⟩ := tag_total input
  rw [wire.field, hhead]
  cases parsed with
  | malformed hs => exact ⟨_, rfl, .malformed hs⟩
  | invalid hs bad => exact ⟨_, rfl, .invalid hs bad⟩
  | @valid k tag hs header =>
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch, lift]
    have hk := (hs.consumption (by decide)).2.1
    obtain ⟨left, rest, split, _, hr⟩ := split_at input k hk
    let number := UScalar.cast .U32 (⟨tag.val / 8, Nat.lt_of_le_of_lt (Nat.div_le_self ..) tag.bound⟩ : Std.U64)
    have num : number.val = tag.val / 8 := by
      apply UScalar.cast_val_of_lt
      change tag.val / 8 < 4294967296
      have : tag.val < 4294967296 := header.2.2
      omega
    let kind : Std.U64 := ⟨tag.val % 8, Nat.lt_of_le_of_lt (Nat.mod_le ..) tag.bound⟩
    have rem : tag % (⟨8, by decide⟩ : Std.U64) = Result.ok kind :=
      UScalar.mod_eq_ok_iff.mpr ⟨by decide, rfl⟩
    rw [UScalar.div_of_ne_zero tag _ (by decide)]
    simp only [bind_ok, split, rem, kind]
    have cases8 : tag.val % 8 = 0 ∨ tag.val % 8 = 1 ∨ tag.val % 8 = 2 ∨
        tag.val % 8 = 3 ∨ tag.val % 8 = 4 ∨ tag.val % 8 = 5 ∨ tag.val % 8 = 6 ∨
        tag.val % 8 = 7 := by omega
    rcases cases8 with h | h | h | h | h | h | h | h
    · obtain ⟨v, got, meaning⟩ := Varint.total rest
      simp only [h, got, bind_ok]
      match v with
      | .Err e =>
        refine ⟨.Err e, rfl, .missing hs header ?_⟩
        rw [← hr, h]
        exact .malformed (.inl rfl) meaning
      | .Ok (n, value) =>
        change Spelling 0 rest.val (.Ok (n.val, value.val)) at meaning
        obtain ⟨size, added, size_val⟩ :=
          payload_width input rest k n hk hr (meaning.consumption (by decide)).2.1
        refine ⟨.Ok (size, ⟨number, .Varint value⟩), ?_, .success hs header ?_ size_val num⟩
        · simp only [bind_ok, added]; rfl
        · rw [← hr, h]; exact .word meaning
    · obtain ⟨v, got, meaning⟩ := Fixed.total rest ⟨8, by decide⟩ (by decide)
      simp only [h, got, bind_ok]
      match v with
      | .Err e =>
        change rest.val.length < 8 ∧ e = .Truncated at meaning
        refine ⟨.Err e, rfl, .missing hs header ?_⟩
        rw [← hr, h, meaning.2]
        exact .truncated64 meaning.1
      | .Ok value =>
        change 8 ≤ rest.val.length ∧ Fixed.Little (rest.val.take 8) value.val at meaning
        obtain ⟨size, added, size_val⟩ :=
          payload_width input rest k ⟨8, by decide⟩ hk hr meaning.1
        refine ⟨.Ok (size, ⟨number, .Fixed64 value⟩), ?_, .success hs header ?_ size_val num⟩
        · simp only [bind_ok, added]; rfl
        · rw [← hr, h]; exact .low64 meaning.1 meaning.2
    · obtain ⟨v, got, meaning⟩ := length_total rest
      simp only [h, got, bind_ok]
      cases meaning with
      | malformed bad =>
        refine ⟨_, rfl, .missing hs header ?_⟩
        rw [← hr, h]
        exact .malformed (.inr rfl) bad
      | truncated word short =>
        refine ⟨.Err .Truncated, rfl, .missing hs header ?_⟩
        rw [← hr, h]
        exact .truncatedBytes word short
      | @valid n len meaning room =>
        have hn := (meaning.consumption (by decide)).2.1
        obtain ⟨_, tail, split', _, ht⟩ := split_at rest n hn
        have remaining : tail.val.length = rest.val.length - n.val := by
          rw [ht, List.length_drop]
        have fits : len.val ≤ tail.val.length := by omega
        obtain ⟨bytes, _, split'', content, _⟩ := split_at tail len fits
        have byte_count : bytes.len.val = len.val := by
          rw [bytes.len_val, content, List.length_take, Nat.min_eq_left fits]
        have copy : alloc.slice.Slice.to_vec core.clone.CloneU8 bytes = .ok bytes :=
          alloc.slice.Slice.to_vec_eq_self_iff.mpr (by intros; rfl)
        obtain ⟨width, add, hw⟩ :=
          payload_width rest tail n bytes.len hn ht (by omega)
        obtain ⟨total, add', ht'⟩ :=
          payload_width input rest k width hk hr (by omega)
        refine ⟨.Ok (total, ⟨number, .Bytes bytes⟩), ?_, .success (n := n.val + len.val)
          hs header ?_ (by omega) num⟩
        · simp only [split', split'', bind_ok, add, copy, add']
          rfl
        · rw [← hr, h]
          exact .bytes meaning room (by rw [content, ht])
    · have zero_width : k + (⟨0, by decide⟩ : Std.Usize) = Result.ok k :=
        UScalar.add_eq_ok_iff.mpr rfl
      refine ⟨.Ok (k, ⟨number, .Start⟩), ?_, .success hs header ?_ (n := 0) rfl num⟩
      · simp only [h, zero_width, bind_ok]; rfl
      · rw [h]; exact .start
    · have zero_width : k + (⟨0, by decide⟩ : Std.Usize) = Result.ok k :=
        UScalar.add_eq_ok_iff.mpr rfl
      refine ⟨.Ok (k, ⟨number, .End⟩), ?_, .success hs header ?_ (n := 0) rfl num⟩
      · simp only [h, zero_width, bind_ok]; rfl
      · rw [h]; exact .stop
    · obtain ⟨v, got, meaning⟩ := Fixed.total rest ⟨4, by decide⟩ (by decide)
      simp only [h, got, bind_ok]
      match v with
      | .Err e =>
        change rest.val.length < 4 ∧ e = .Truncated at meaning
        refine ⟨.Err e, rfl, .missing hs header ?_⟩
        rw [← hr, h, meaning.2]
        exact .truncated32 meaning.1
      | .Ok value =>
        change 4 ≤ rest.val.length ∧ Fixed.Little (rest.val.take 4) value.val at meaning
        have fits : value.val < UScalarTy.U32.size := by
          have bound := meaning.2.bound
          rw [List.length_take, Nat.min_eq_left meaning.1] at bound
          exact bound
        obtain ⟨size, added, size_val⟩ :=
          payload_width input rest k ⟨4, by decide⟩ hk hr meaning.1
        refine ⟨.Ok (size, ⟨number, .Fixed32 (UScalar.cast .U32 value)⟩), ?_,
          .success hs header ?_ size_val num⟩
        · simp only [bind_ok, added]; rfl
        · rw [← hr, h]
          exact .low32 meaning.1 (by rw [UScalar.cast_val_of_lt _ fits]; exact meaning.2)
    · refine ⟨.Err .InvalidTag, ?_, .missing hs header (.invalid (by omega))⟩
      simp only [h]
    · refine ⟨.Err .InvalidTag, ?_, .missing hs header (.invalid (by omega))⟩
      simp only [h]

theorem exact_result (input : Slice Std.U8) (answer : Decoded) :
    wire.field input = .ok answer ↔ Meaning input.val answer := by
  obtain ⟨actual, eq, spec⟩ := total input
  rw [eq, Result.ok.injEq]
  exact ⟨fun same => same ▸ spec, spec.unique⟩

end AuthzProof.Field
