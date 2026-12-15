module
public import AuthzProof.Laws

/-!
At the raw-text boundary (§§3.4, 4.2), accept complete UTF-8 scalar encodings
and preserve their bytes. `Utf8Valid` is a grammar for whole scalars. The
loop invariant below describes which suffixes can finish a pending scalar.

The iterator model tracks the unvisited elements of a live Rust borrow;
advancing `slice::Iter<u8>` reads one byte and moves within that borrow or
to its end. The generated validator performs no allocation. Its only
checked subtraction is by one from a nonzero `u8`.

For `Text::parse`, `alloc/src/slice.rs:372–460` at the pinned Rust revision
uses `Vec::with_capacity_in(len, Global)` and the bulk-copy specialization
for `u8` (`core/src/clone.rs:705–745`). A live `&[u8]` has `len ≤ isize::MAX`
(`core/src/slice/raw.rs:31`); size and alignment are both one byte, so the
requested byte count is `len` with no padding. The copy therefore needs
no capacity growth and the empty case needs no allocation. The modeled
`Slice` length bound alone does not imply this byte-layout premise. For a
nonempty copy, correspondence also requires the allocator to return
usable storage; the Lean result does not model allocation failure.
-/

@[expose] public section
open Aeneas.Bounded authz
open Aeneas.Bounded.core.slice.iter

namespace AuthzProof
namespace Utf8

private abbrev u8 (n : Nat) (h : n < UScalarTy.U8.size := by decide) : Std.U8 := ⟨n, h⟩

-- A partial scalar needs one byte in each of these intervals, then whole scalars.
private inductive Completes : List (Nat × Nat) → List Std.U8 → Prop
  | boundary : Utf8Valid xs → Completes [] xs
  | byte : lo ≤ b.val → b.val ≤ hi → Completes ranges xs →
      Completes ((lo, hi) :: ranges) (b :: xs)

@[simp] private theorem completes_boundary :
    Completes [] xs ↔ Utf8Valid xs :=
  ⟨fun h => by cases h with | boundary h => exact h, .boundary⟩

@[simp] private theorem completes_byte :
    Completes ((lo, hi) :: ranges) (b :: xs) ↔
      lo ≤ b.val ∧ b.val ≤ hi ∧ Completes ranges xs :=
  ⟨fun h => by cases h with | byte h₁ h₂ rest => exact ⟨h₁, h₂, rest⟩,
    fun ⟨h₁, h₂, rest⟩ => .byte h₁ h₂ rest⟩

-- When a count is positive, `n` here counts the bytes after the next one.
private abbrev intervals (remaining lo hi : Nat) : List (Nat × Nat) :=
  match remaining with
  | 0 => []
  | n + 1 => (lo, hi) :: List.replicate n (128, 191)

private inductive Lead : Std.U8 → List (Nat × Nat) → Prop
  | ascii : a.val < 128 → Lead a []
  | two : 194 ≤ a.val → a.val < 224 → Lead a [(128, 191)]
  | three : 224 ≤ a.val → a.val < 240 →
      Lead a [(if a.val = 224 then 160 else 128, if a.val = 237 then 159 else 191), (128, 191)]
  | four : 240 ≤ a.val → a.val ≤ 244 →
      Lead a [(if a.val = 240 then 144 else 128, if a.val = 244 then 143 else 191),
        (128, 191), (128, 191)]

private theorem Lead.unique {a p q} (h : Lead a p) (k : Lead a q) : p = q := by
  cases h <;> cases k <;> first | rfl | omega

private theorem three_second (lead b : Nat) :
    ((if lead = 224 then 160 else 128) ≤ b ∧ b ≤ (if lead = 237 then 159 else 191)) ↔
    (128 ≤ b ∧ b < 192) ∧ (lead = 224 → 160 ≤ b) ∧ (lead = 237 → b < 160) := by
  by_cases minimum : lead = 224 <;> by_cases surrogate : lead = 237 <;>
    simp [minimum, surrogate] <;> omega

private theorem four_second (lead b : Nat) :
    ((if lead = 240 then 144 else 128) ≤ b ∧ b ≤ (if lead = 244 then 143 else 191)) ↔
    (128 ≤ b ∧ b < 192) ∧ (lead = 240 → 144 ≤ b) ∧ (lead = 244 → b < 144) := by
  by_cases minimum : lead = 240 <;> by_cases maximum : lead = 244 <;>
    simp [minimum, maximum] <;> omega

private theorem continuation_iff (b : Std.U8) :
    Utf8Continuation b ↔ 128 ≤ b.val ∧ b.val ≤ 191 := by
  unfold Utf8Continuation
  omega

private theorem valid_cons {a : Std.U8} {xs : List Std.U8} :
    Utf8Valid (a :: xs) ↔ ∃ ranges, Lead a ranges ∧ Completes ranges xs := by
  constructor
  · intro h
    generalize layout : a :: xs = whole at h
    cases h with
    | nil => cases layout
    | cons head tail =>
      cases head with
      | ascii h =>
        cases layout
        exact ⟨_, .ascii h, .boundary tail⟩
      | two h first =>
        cases layout
        obtain ⟨lo, hi⟩ := (continuation_iff _).mp first
        exact ⟨_, .two h.1 h.2, .byte lo hi (.boundary tail)⟩
      | three h first notOverlong notSurrogate second =>
        cases layout
        obtain ⟨lo, hi⟩ := (three_second _ _).mpr ⟨first, notOverlong, notSurrogate⟩
        obtain ⟨lo₂, hi₂⟩ := (continuation_iff _).mp second
        exact ⟨_, .three h.1 h.2, .byte lo hi (.byte lo₂ hi₂ (.boundary tail))⟩
      | four h first notOverlong inRange second third =>
        cases layout
        obtain ⟨lo, hi⟩ := (four_second _ _).mpr ⟨first, notOverlong, inRange⟩
        obtain ⟨lo₂, hi₂⟩ := (continuation_iff _).mp second
        obtain ⟨lo₃, hi₃⟩ := (continuation_iff _).mp third
        exact ⟨_, .four h.1 h.2, .byte lo hi (.byte lo₂ hi₂ (.byte lo₃ hi₃ (.boundary tail)))⟩
  · rintro ⟨ranges, lead, rest⟩
    cases lead with
    | ascii h =>
      exact .cons (.ascii h) (completes_boundary.mp rest)
    | two h₁ h₂ =>
      cases rest with
      | byte lo hi tail =>
        exact .cons (.two ⟨h₁, h₂⟩ ((continuation_iff _).mpr ⟨lo, hi⟩))
          (completes_boundary.mp tail)
    | three h₁ h₂ =>
      cases rest with
      | byte lo hi rest =>
        cases rest with
        | byte lo₂ hi₂ tail =>
          obtain ⟨first, notOverlong, notSurrogate⟩ := (three_second _ _).mp ⟨lo, hi⟩
          exact .cons (.three ⟨h₁, h₂⟩ first notOverlong notSurrogate
            ((continuation_iff _).mpr ⟨lo₂, hi₂⟩)) (completes_boundary.mp tail)
    | four h₁ h₂ =>
      cases rest with
      | byte lo hi rest =>
        cases rest with
        | byte lo₂ hi₂ rest =>
          cases rest with
          | byte lo₃ hi₃ tail =>
            obtain ⟨first, notOverlong, inRange⟩ := (four_second _ _).mp ⟨lo, hi⟩
            exact .cons (.four ⟨h₁, h₂⟩ first notOverlong inRange
              ((continuation_iff _).mpr ⟨lo₂, hi₂⟩) ((continuation_iff _).mpr ⟨lo₃, hi₃⟩))
              (completes_boundary.mp tail)

private abbrev step :=
  fun (iter, remaining, low, high) => name.valid_utf8_loop.body iter remaining low high

private theorem u8_eq (a b : Std.U8) : (a = b) ↔ a.val = b.val :=
  ⟨congrArg UScalar.val, UScalar.val_inj⟩

private theorem u8_lt (a b : Std.U8) : (a < b) ↔ a.val < b.val := Iff.rfl
private theorem u8_le (a b : Std.U8) : (a ≤ b) ↔ a.val ≤ b.val := Iff.rfl
private theorem u8_val (n : Nat) (h : n < UScalarTy.U8.size) : (u8 n h).val = n := rfl

local macro "reduce_lead_body" : tactic =>
  `(tactic| simp only [step, name.valid_utf8_loop.body, IteratorSliceIter.next_cons, bind_ok,
    bne_self_eq_false, Bool.false_eq_true, u8_le, u8_eq, u8_val, Nat.zero_le, ite_true, ite_false])

-- At a scalar boundary, the generated step either finds a legal lead or refuses.
set_option maxHeartbeats 1000000 in
private theorem lead_step (a : Std.U8) (xs : List Std.U8) :
    (∃ n lo hi : Std.U8, step (⟨a :: xs⟩, u8 0, u8 128, u8 191) =
        .ok (.cont (⟨xs⟩, n, lo, hi)) ∧
      (n.val = 0 → lo.val = 128 ∧ hi.val = 191) ∧ Lead a (intervals n.val lo.val hi.val)) ∨
    (step (⟨a :: xs⟩, u8 0, u8 128, u8 191) = .ok (.done false) ∧ ¬ Utf8Valid (a :: xs)) := by
  by_cases ascii : a.val < 128
  · refine .inl ⟨u8 0, u8 128, u8 191, ?_, fun _ => ⟨rfl, rfl⟩, .ascii ascii⟩
    reduce_lead_body
    rw [ite_eq_left (show a.val ≤ 127 by omega)]
  by_cases two : 194 ≤ a.val ∧ a.val < 224
  · refine .inl ⟨u8 1, u8 128, u8 191, ?_, by decide, .two two.1 two.2⟩
    reduce_lead_body
    rw [ite_eq_right (show ¬ a.val ≤ 127 by omega), ite_eq_left two.1,
      ite_eq_left (show a.val ≤ 223 by omega)]
  by_cases three : 224 ≤ a.val ∧ a.val < 240
  · refine .inl ⟨u8 2, if a.val = 224 then u8 160 else u8 128,
      if a.val = 237 then u8 159 else u8 191, ?_, ?_, ?_⟩
    · reduce_lead_body
      rw [ite_eq_right (show ¬ a.val ≤ 127 by omega), ite_eq_left (show 194 ≤ a.val by omega),
        ite_eq_right (show ¬ a.val ≤ 223 by omega), ite_eq_left three.1,
        ite_eq_left (show a.val ≤ 239 by omega)]
      by_cases minimum : a.val = 224 <;> by_cases surrogate : a.val = 237 <;>
        simp [minimum, surrogate]
    · intro h
      cases h
    · by_cases minimum : a.val = 224 <;> by_cases surrogate : a.val = 237 <;>
        simpa [minimum, surrogate, u8_val, intervals] using (Lead.three three.1 three.2)
  by_cases four : 240 ≤ a.val ∧ a.val ≤ 244
  · refine .inl ⟨u8 3, if a.val = 240 then u8 144 else u8 128,
      if a.val = 244 then u8 143 else u8 191, ?_, ?_, ?_⟩
    · reduce_lead_body
      rw [ite_eq_right (show ¬ a.val ≤ 127 by omega), ite_eq_left (show 194 ≤ a.val by omega),
        ite_eq_right (show ¬ a.val ≤ 223 by omega), ite_eq_left (show 224 ≤ a.val by omega),
        ite_eq_right (show ¬ a.val ≤ 239 by omega), ite_eq_left four.1, ite_eq_left four.2]
      by_cases minimum : a.val = 240 <;> by_cases maximum : a.val = 244 <;>
        simp [minimum, maximum]
    · intro h
      cases h
    · by_cases minimum : a.val = 240 <;> by_cases maximum : a.val = 244 <;>
        simpa [minimum, maximum, u8_val, intervals] using (Lead.four four.1 four.2)
  refine .inr ⟨?_, ?_⟩
  · reduce_lead_body
    by_cases lower : 194 ≤ a.val
    · rw [ite_eq_right (show ¬ a.val ≤ 127 by omega), ite_eq_left lower,
        ite_eq_right (show ¬ a.val ≤ 223 by omega)]
      by_cases middle : 224 ≤ a.val
      · rw [ite_eq_left middle, ite_eq_right (show ¬ a.val ≤ 239 by omega)]
        by_cases upper : 240 ≤ a.val
        · rw [ite_eq_left upper, ite_eq_right (show ¬ a.val ≤ 244 by omega)]
        · rw [ite_eq_right upper]
      · rw [ite_eq_right middle, ite_eq_right (show ¬ 240 ≤ a.val by omega)]
    · rw [ite_eq_right (show ¬ a.val ≤ 127 by omega), ite_eq_right lower,
        ite_eq_right (show ¬ 224 ≤ a.val by omega), ite_eq_right (show ¬ 240 ≤ a.val by omega)]
  · intro valid
    obtain ⟨_, lead, _⟩ := valid_cons.mp valid
    cases lead <;> omega

private theorem intervals_succ (n lo hi : Nat) :
    intervals (n + 1) lo hi = (lo, hi) :: intervals n 128 191 := by
  cases n <;> rfl

-- One body execution per consumed byte, plus the final iterator test unless
-- a byte already caused refusal. The bound counts both kinds of final step.
private theorem scan (xs : List Std.U8) (n lo hi : Std.U8)
    (reset : n.val = 0 → lo.val = 128 ∧ hi.val = 191) :
    ∃ count b, count ≤ xs.length + 1 ∧ Runs step (⟨xs⟩, n, lo, hi) count (.ok b) ∧
      (b = true ↔ Completes (intervals n.val lo.val hi.val) xs) := by
  induction xs generalizing n lo hi with
  | nil =>
    refine ⟨1, decide (n = u8 0), by simp, .done ?_, ?_⟩
    · simp [step, name.valid_utf8_loop.body]
    · change (decide (n = u8 0) = true) ↔ _
      simp only [decide_eq_true_eq, u8_eq]
      cases hn : n.val with
      | zero => exact ⟨fun _ => .boundary .nil, fun _ => rfl⟩
      | succ k =>
        constructor <;> intro h <;> cases h
  | cons a xs ih =>
    by_cases zero : n.val = 0
    · obtain ⟨lower, upper⟩ := reset zero
      have hn : n = u8 0 := UScalar.val_inj zero
      have hl : lo = u8 128 := UScalar.val_inj lower
      have hh : hi = u8 191 := UScalar.val_inj upper
      subst n lo hi
      rcases lead_step a xs with ⟨next, lo, hi, transition, nextReset, lead⟩ | ⟨refuse, invalid⟩
      · obtain ⟨count, b, bound, run, good⟩ := ih next lo hi nextReset
        refine ⟨count + 1, b, by simpa using Nat.succ_le_succ bound, .cont transition run, ?_⟩
        rw [completes_boundary, good, valid_cons]
        exact ⟨fun h => ⟨_, lead, h⟩,
          fun ⟨_, other, h⟩ => lead.unique other ▸ h⟩
      · exact ⟨1, false, by simp, .done refuse, by simp [invalid]⟩
    · have nonzero : n ≠ u8 0 := fun h => zero ((u8_eq ..).mp h)
      let next := u8 (n.val - 1) (Nat.lt_of_le_of_lt (Nat.sub_le ..) n.bound)
      have down : n - u8 1 = Result.ok next :=
        UScalar.sub_of_le n (u8 1) (by change 1 ≤ n.val; omega)
      have count : n.val = next.val + 1 := by dsimp [next]; omega
      have spec := @completes_byte lo.val hi.val (intervals next.val 128 191) a xs
      rw [← intervals_succ, ← count] at spec
      by_cases inRange : lo.val ≤ a.val ∧ a.val ≤ hi.val
      · obtain ⟨k, b, bound, run, good⟩ := ih next (u8 128) (u8 191) (fun _ => ⟨rfl, rfl⟩)
        refine ⟨k + 1, b, by simpa using Nat.succ_le_succ bound, .cont ?_ run, ?_⟩
        · simp [step, name.valid_utf8_loop.body, nonzero, u8_lt, down,
            Nat.not_lt_of_ge inRange.1, Nat.not_lt_of_ge inRange.2]
        · simpa only [spec, inRange.1, inRange.2, true_and] using good
      · refine ⟨1, false, by simp, .done ?_, ?_⟩
        · by_cases low : a.val < lo.val
          · simp [step, name.valid_utf8_loop.body, nonzero, u8_lt, low]
          · have high : hi.val < a.val := by omega
            simp [step, name.valid_utf8_loop.body, nonzero, u8_lt, low, high]
        · simp only [Bool.false_eq_true, false_iff, spec]
          exact fun h => inRange ⟨h.1, h.2.1⟩

end Utf8

/-- The generated validator terminates with the exact UTF-8 verdict on every
modeled slice, including malformed bytes. -/
theorem utf8Test : Utf8Test := by
  intro bytes
  obtain ⟨count, b, bound, run, good⟩ :=
    Utf8.scan bytes.val (Utf8.u8 0) (Utf8.u8 128) (Utf8.u8 191) (fun _ => ⟨rfl, rfl⟩)
  refine ⟨b, ?_, good.trans Utf8.completes_boundary⟩
  simp only [name.valid_utf8, into_iter_eq_ok, bind_ok, name.valid_utf8_loop, loop]
  exact run.iterate_eq bound

namespace Utf8

/-- `Text::parse` returns the original bytes or the typed UTF-8 refusal.
This is total in the live-element model, which does not allocate Rust memory. -/
theorem parse_total (bytes : Slice Std.U8) :
    (Utf8Valid bytes.val ∧ name.Text.parse bytes = .ok (.Ok bytes)) ∨
      (¬ Utf8Valid bytes.val ∧ name.Text.parse bytes = .ok (.Err .InvalidUtf8)) := by
  obtain ⟨b, eq, valid⟩ := utf8Test bytes
  have copy : alloc.slice.Slice.to_vec core.clone.CloneU8 bytes = .ok bytes :=
    alloc.slice.Slice.to_vec_eq_self_iff.mpr fun x _ => core.clone.CloneU8_clone x
  cases b with
  | false =>
    refine .inr ⟨?_, by simp [name.Text.parse, eq]⟩
    intro h
    cases valid.mpr h
  | true => exact .inl ⟨valid.mp rfl, by simp [name.Text.parse, eq, copy]⟩

theorem parse_ok_iff (bytes : Slice Std.U8) (text : name.Text) :
    name.Text.parse bytes = .ok (.Ok text) ↔ Utf8Valid bytes.val ∧ text.val = bytes.val := by
  rcases parse_total bytes with ⟨valid, eq⟩ | ⟨invalid, eq⟩
  · simp [eq, valid, Slice.eq_iff_val_eq, eq_comm]
  · simp [eq, invalid]

theorem parse_err_iff (bytes : Slice Std.U8) (error : name.NameError) :
    name.Text.parse bytes = .ok (.Err error) ↔ ¬ Utf8Valid bytes.val ∧ error = .InvalidUtf8 := by
  rcases parse_total bytes with ⟨valid, eq⟩ | ⟨invalid, eq⟩
  · simp [eq, valid]
  · simp [eq, invalid, eq_comm]

private abbrev bytes (xs : List Std.U8) (fits : xs.length < UScalarTy.Usize.size := by decide) :
    Slice Std.U8 := ⟨xs, fits⟩

-- These checks compare the entire validator and parser results, including the
-- typed error or exact byte vector. Successes include both ends of each width.
private theorem empty_reduce :
    (name.valid_utf8 (bytes []), name.Text.parse (bytes [])) =
      (.ok true, .ok (.Ok (bytes []))) := rfl

private theorem ascii_reduce :
    let input := bytes [u8 0x00, u8 0x7F]
    (name.valid_utf8 input, name.Text.parse input) = (.ok true, .ok (.Ok input)) := rfl

private theorem two_endpoints_reduce :
    -- U+0080 and U+07FF
    let input := bytes [u8 0xC2, u8 0x80, u8 0xDF, u8 0xBF]
    (name.valid_utf8 input, name.Text.parse input) = (.ok true, .ok (.Ok input)) := rfl

private theorem three_endpoints_reduce :
    -- U+0800, U+D7FF, U+E000 and U+FFFF
    let input := bytes [u8 0xE0, u8 0xA0, u8 0x80, u8 0xED, u8 0x9F, u8 0xBF,
      u8 0xEE, u8 0x80, u8 0x80, u8 0xEF, u8 0xBF, u8 0xBF]
    (name.valid_utf8 input, name.Text.parse input) = (.ok true, .ok (.Ok input)) := rfl

private theorem four_endpoints_reduce :
    -- U+10000 and U+10FFFF followed by ASCII.
    let input := bytes [u8 0xF0, u8 0x90, u8 0x80, u8 0x80, u8 0xF4, u8 0x8F, u8 0xBF, u8 0xBF,
      u8 0x41]
    (name.valid_utf8 input, name.Text.parse input) = (.ok true, .ok (.Ok input)) := rfl

private theorem stray_continuation_reduce :
    let input := bytes [u8 0x80]
    (name.valid_utf8 input, name.Text.parse input) = (.ok false, .ok (.Err .InvalidUtf8)) := rfl

private theorem low_continuation_reduce :
    let input := bytes [u8 0xC2, u8 0x7F]
    (name.valid_utf8 input, name.Text.parse input) = (.ok false, .ok (.Err .InvalidUtf8)) := rfl

private theorem high_continuation_reduce :
    let input := bytes [u8 0xC2, u8 0xC0]
    (name.valid_utf8 input, name.Text.parse input) = (.ok false, .ok (.Err .InvalidUtf8)) := rfl

private theorem truncated_reduce :
    let input := bytes [u8 0x41, u8 0xF0, u8 0x90, u8 0x80]
    (name.valid_utf8 input, name.Text.parse input) = (.ok false, .ok (.Err .InvalidUtf8)) := rfl

private theorem overlong_two_reduce :
    let input := bytes [u8 0xC1, u8 0xBF]
    (name.valid_utf8 input, name.Text.parse input) = (.ok false, .ok (.Err .InvalidUtf8)) := rfl

private theorem overlong_three_reduce :
    let input := bytes [u8 0xE0, u8 0x9F, u8 0xBF]
    (name.valid_utf8 input, name.Text.parse input) = (.ok false, .ok (.Err .InvalidUtf8)) := rfl

private theorem surrogate_reduce :
    let input := bytes [u8 0xED, u8 0xA0, u8 0x80]
    (name.valid_utf8 input, name.Text.parse input) = (.ok false, .ok (.Err .InvalidUtf8)) := rfl

private theorem overlong_four_reduce :
    let input := bytes [u8 0xF0, u8 0x8F, u8 0xBF, u8 0xBF]
    (name.valid_utf8 input, name.Text.parse input) = (.ok false, .ok (.Err .InvalidUtf8)) := rfl

private theorem above_scalar_range_reduce :
    let input := bytes [u8 0xF4, u8 0x90, u8 0x80, u8 0x80]
    (name.valid_utf8 input, name.Text.parse input) = (.ok false, .ok (.Err .InvalidUtf8)) := rfl

private theorem invalid_lead_reduce :
    let input := bytes [u8 0xF5, u8 0x80, u8 0x80, u8 0x80]
    (name.valid_utf8 input, name.Text.parse input) = (.ok false, .ok (.Err .InvalidUtf8)) := rfl

#reduce name.Text.parse (bytes [u8 0xF4, u8 0x8F, u8 0xBF, u8 0xBF])
#reduce name.Text.parse (bytes [u8 0xED, u8 0xA0, u8 0x80])

#print axioms utf8Test
#print axioms parse_total
#print axioms parse_ok_iff
#print axioms parse_err_iff
#print axioms empty_reduce
#print axioms ascii_reduce
#print axioms two_endpoints_reduce
#print axioms three_endpoints_reduce
#print axioms four_endpoints_reduce
#print axioms stray_continuation_reduce
#print axioms low_continuation_reduce
#print axioms high_continuation_reduce
#print axioms truncated_reduce
#print axioms overlong_two_reduce
#print axioms overlong_three_reduce
#print axioms surrogate_reduce
#print axioms overlong_four_reduce
#print axioms above_scalar_range_reduce
#print axioms invalid_lead_reduce

end Utf8
end AuthzProof
