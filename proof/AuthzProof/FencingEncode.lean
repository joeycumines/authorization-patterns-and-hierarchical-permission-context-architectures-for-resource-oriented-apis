module
public import AuthzProof.FencingLex
public import AuthzProof.Gives

/-! The formatter emits canonical unsigned decimal, including at the full
`u64` boundary. This is also the decimal primitive used by cache keys. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.FreshnessComplete
open Gives
set_option linter.unusedSimpArgs false

private def PrintedDigits (ds : List Std.Usize) : List Std.U8 :=
  ds.reverse.map fun d => digitByteFromMod d.val

theorem decimal_last (n : Nat) :
    DecimalBytesSpec n = DecDigits (n / 10) ++ [digitByteFromMod n] := by
  by_cases z : n = 0
  · subst n
    rw [decimalBytesSpec_zero]
    change [⟨48, by decide⟩] = DecDigits 0 ++ _
    rw [decDigits_zero]
    rfl
  · rw [decimalBytesSpec_pos z, decDigits_pos z]

private abbrev collectBody (x : Std.U64 × Slice Std.Usize × Std.Usize) :=
  freshness.push_number_loop0.body x.1 x.2.1 x.2.2

private theorem collect (remaining : Nat) (value : Std.U64) (digits : Slice Std.Usize)
    (width : Std.Usize) (positive : 0 < remaining) (capacity : width.val + remaining = 20)
    (fits : value.val < 10 ^ remaining) (size : digits.val.length = width.val)
    (small : ∀ d ∈ digits.val, d.val < 10) :
    ∃ final fuel, fuel ≤ remaining ∧ Runs collectBody (value, digits, width) fuel (.ok final) ∧
      final.val.length ≤ 20 ∧ (∀ d ∈ final.val, d.val < 10) ∧
      PrintedDigits final.val = DecimalBytesSpec value.val ++ PrintedDigits digits.val := by
  induction remaining generalizing value digits width with
  | zero => omega
  | succ tail ih =>
    have room : width.val + 1 < UScalarTy.Usize.size :=
      Nat.lt_of_le_of_lt (by omega : width.val + 1 ≤ 20) (by decide)
    let w : Std.Usize := ⟨width.val+1, room⟩
    let ten : Std.U64 := ⟨10, by decide⟩
    let rem : Std.U64 := ⟨value.val % 10, Nat.lt_of_le_of_lt (Nat.mod_le ..) value.bound⟩
    let quo : Std.U64 := ⟨value.val / 10, Nat.lt_of_le_of_lt (Nat.div_le_self ..) value.bound⟩
    let digit := UScalar.cast .Usize rem
    have digitVal : digit.val = value.val % 10 :=
      UScalar.cast_val_of_lt _ (Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < 10)) (by decide))
    let grown : Slice Std.Usize := ⟨digits.val ++ [digit], by
      simp only [List.length_append, List.length_singleton, size]; exact room⟩
    have put : alloc.vec.Vec.push digits digit = .ok grown := alloc.vec.Vec.push_eq_ok_iff.mpr rfl
    have expanded : ∀ d ∈ grown.val, d.val < 10 := by
      intro d h
      rcases List.mem_append.mp h with previous | last
      · exact small d previous
      cases List.mem_singleton.mp last
      rw [digitVal]; exact Nat.mod_lt _ (by decide)
    have rendered : PrintedDigits grown.val = digitByteFromMod value.val :: PrintedDigits digits.val := by
      unfold PrintedDigits
      simp [grown, digitVal, digitByteFromMod, Nat.mod_mod]
    have accept : width < (⟨20, by decide⟩ : Std.Usize) := by change width.val < 20; omega
    have modExec : value % ten = Result.ok rem := UScalar.mod_of_ne_zero _ _ (by decide)
    have divExec : value / ten = Result.ok quo := UScalar.div_of_ne_zero _ _ (by decide)
    have inc : width + (⟨1, by decide⟩ : Std.Usize) = Result.ok w := UScalar.add_of_lt _ _ room
    have body : collectBody (value, digits, width) =
        (if quo = (⟨0, by decide⟩ : Std.U64) then .ok (.done grown) else .ok (.cont (quo, grown, w))) := by
      simp [collectBody, freshness.push_number_loop0.body, accept, ← show ten = ⟨10, by decide⟩ from rfl,
        modExec, divExec, lift, put, inc, digit]
    by_cases done : quo = (⟨0, by decide⟩ : Std.U64)
    · have zero : value.val / 10 = 0 := congrArg UScalar.val done
      refine ⟨grown, 1, by omega, .done (by simp [body, done]), by simp [grown, size]; omega, expanded, ?_⟩
      simp [rendered, decimal_last, zero, decDigits_zero]
    have qFits : quo.val < 10 ^ tail := by
      apply Nat.div_lt_of_lt_mul
      simpa [quo, Nat.pow_succ, Nat.mul_comm] using fits
    have qNonzero : quo.val ≠ 0 := fun h => done (UScalar.val_inj h)
    have tailPos : 0 < tail := by cases tail <;> simp at qFits ⊢ <;> omega
    obtain ⟨out, fuel, bound, run, outSize, outAll, content⟩ :=
      ih quo grown w tailPos (by dsimp [w]; omega) qFits (by simp [grown, w, size]) expanded
    refine ⟨out, fuel+1, by omega, .cont (by simp [body, done]) run, outSize, outAll, ?_⟩
    rw [content, rendered, decimalBytesSpec_pos qNonzero, decimal_last]
    simp [quo, List.append_assoc]

private def DigitText (d : Std.Usize) : Str :=
  ⟨⟨[digitByteFromMod d.val], by change 1 < UScalarTy.Usize.size; decide⟩⟩

private theorem printed_digit (d : Std.Usize) (small : d.val < 10) :
    ∃ front rest last,
      core.str.Str.split_at (Str.ofBytes [48,49,50,51,52,53,54,55,56,57]) d = .ok (front, rest) ∧
      core.str.Str.split_at rest (⟨1, by decide⟩ : Std.Usize) = .ok (DigitText d, last) := by
  have choices : d.val = 0 ∨ d.val = 1 ∨ d.val = 2 ∨ d.val = 3 ∨ d.val = 4 ∨
      d.val = 5 ∨ d.val = 6 ∨ d.val = 7 ∨ d.val = 8 ∨ d.val = 9 := by omega
  rcases choices with h | h | h | h | h | h | h | h | h | h
  all_goals
    rw [show d = ⟨_, by decide⟩ from UScalar.val_inj h]
    exact ⟨_, _, _, rfl, rfl⟩

private abbrev printBody (digits : Slice Std.Usize) (x : Str × Std.Usize) :=
  freshness.push_number_loop1.body digits x.1 x.2

private theorem print_digits (digits : Slice Std.Usize) (small : ∀ d ∈ digits.val, d.val < 10)
    (remaining : Nat) (out : Str) (i : Std.Usize) (position : i.val = remaining)
    (inside : remaining ≤ digits.val.length)
    (room : out.bytes.val.length + remaining < UScalarTy.Usize.size) :
    ∃ final, Runs (printBody digits) (out, i) (remaining + 1) (.ok final) ∧
      final.bytes.val = out.bytes.val ++ PrintedDigits (digits.val.take remaining) := by
  induction remaining generalizing out i with
  | zero =>
    have stop : ¬ (⟨0, by decide⟩ : Std.Usize) < i := by change ¬ 0 < i.val; omega
    exact ⟨out, .done (by simp [printBody, freshness.push_number_loop1.body, stop]), by simp [PrintedDigits]⟩
  | succ rest ih =>
    have more : (⟨0, by decide⟩ : Std.Usize) < i := by change 0 < i.val; omega
    have previous : rest < digits.val.length := by omega
    let j : Std.Usize := ⟨rest, Nat.lt_trans previous digits.bound⟩
    let d := digits.val[rest]
    have sub : i - (⟨1, by decide⟩ : Std.Usize) = Result.ok j := by
      have one : (⟨1, by decide⟩ : Std.Usize).val ≤ i.val := by change 1 ≤ i.val; omega
      rw [UScalar.sub_of_le i _ one]
      exact congrArg Result.ok (UScalar.val_inj (by change i.val - 1 = rest; omega))
    have index : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) digits j = .ok d := by
      simp only [alloc.vec.Vec.index_usize_eq, alloc.vec.Vec.deref_eq]
      exact Slice.index_usize_of_lt digits j previous
    obtain ⟨next, append, bytes⟩ := Text.append out (DigitText d) (by change out.bytes.val.length + 1 < _; omega)
    have nextRoom : next.bytes.val.length + rest < UScalarTy.Usize.size := by
      rw [bytes, List.length_append]
      change out.bytes.val.length + 1 + rest < _
      omega
    obtain ⟨final, run, content⟩ := ih next j rfl (by omega) nextRoom
    have go : printBody digits (out,i) = .ok (.cont (next,j)) := by
      obtain ⟨_, _, _, first, second⟩ := printed_digit d (small d (List.getElem_mem previous))
      simp only [printBody, freshness.push_number_loop1.body, more, ite_true, sub, bind_ok, index, first, second, append]
    refine ⟨final, by simpa [Nat.add_assoc] using Runs.cont go run, ?_⟩
    have taken : digits.val.take (rest+1) = digits.val.take rest ++ [d] := by
      rw [List.take_add_one, List.getElem?_eq_getElem previous]
      rfl
    rw [content, bytes, taken]
    simp only [PrintedDigits, DigitText, List.append_assoc, List.reverse_append, List.reverse_singleton,
      List.map_append, List.map_cons, List.map_nil]

theorem push_number (out : Str) (value : Std.U64)
    (room : out.bytes.val.length + (DecimalBytesSpec value.val).length < UScalarTy.Usize.size) :
    Gives Eq (freshness.push_number out value)
      (fun result => result.bytes.val = out.bytes.val ++ DecimalBytesSpec value.val) := by
  let zero : Std.Usize := ⟨0, by decide⟩
  let empty : Slice Std.Usize := alloc.vec.Vec.new _
  have bound : value.val < 10 ^ 20 := Nat.lt_trans value.bound (by decide)
  obtain ⟨digits, fuel, count, run, size, small, content⟩ :=
    collect 20 value empty zero (by decide) rfl bound rfl (by simp [empty, alloc.vec.Vec.new])
  have collectDone : freshness.push_number_loop0 value empty zero = .ok digits := by
    apply run.iterate_eq
    change fuel ≤ UScalarTy.Usize.size - 0
    exact Nat.le_trans count (by decide)
  have decimal : PrintedDigits digits.val = DecimalBytesSpec value.val := by simpa [PrintedDigits, empty, alloc.vec.Vec.new] using content
  have digitsRoom : out.bytes.val.length + digits.val.length < UScalarTy.Usize.size := by
    have eq := congrArg List.length decimal
    simp [PrintedDigits] at eq
    omega
  obtain ⟨final, print, bytes⟩ := print_digits digits small digits.val.length out
    (alloc.vec.Vec.len digits) (by simp) (Nat.le_refl _) digitsRoom
  have printDone : freshness.push_number_loop1 out digits (alloc.vec.Vec.len digits) = .ok final := by
    apply print.iterate_eq
    change digits.val.length + 1 ≤ UScalarTy.Usize.size - (alloc.vec.Vec.len digits).val
    rw [alloc.vec.Vec.len_val]
    have large : 41 ≤ UScalarTy.Usize.size := by decide
    omega
  have output : final.bytes.val = out.bytes.val ++ DecimalBytesSpec value.val := by simpa [decimal] using bytes
  refine ⟨final, final, ?_, rfl, fun t => ⟨?_, fun eq => eq.symm ▸ output⟩⟩
  · simp [freshness.push_number, collectDone, printDone, empty, zero]
  · intro eq
    cases t
    cases final
    exact congrArg Str.mk (Slice.val_inj (eq.trans output.symm))

def TokenBytes (r : freshness.Revision) : List Std.U8 :=
  (Str.ofBytes [118,49,58]).bytes.val ++ r.authority.bytes.val ++
    (Str.ofBytes [58]).bytes.val ++ DecimalBytesSpec r.epoch.val ++
    (Str.ofBytes [58]).bytes.val ++ DecimalBytesSpec r.counter.val

theorem revision_to_token (r : freshness.Revision)
    (room : (TokenBytes r).length < UScalarTy.Usize.size) :
    Gives Eq (freshness.Revision.to_token r)
      (fun token => (token : Str).bytes.val = TokenBytes r) := by
  let version := Str.ofBytes [118,49,58]
  let colon := Str.ofBytes [58]
  have cap : version.bytes.val.length + r.authority.bytes.val.length + colon.bytes.val.length +
      (DecimalBytesSpec r.epoch.val).length + colon.bytes.val.length + (DecimalBytesSpec r.counter.val).length <
      UScalarTy.Usize.size := by simpa [TokenBytes, version, colon, List.length_append, Nat.add_assoc] using room
  obtain ⟨head, h, hbytes⟩ := Text.append version r.authority (by omega)
  obtain ⟨first, f, fbytes⟩ := Text.append head colon (by rw [hbytes, List.length_append]; omega)
  obtain ⟨middle, _, m, rfl, mSpec⟩ := push_number first r.epoch
    (by rw [fbytes, hbytes]; simp only [List.length_append]; omega)
  have mbytes := (mSpec middle).mpr rfl
  obtain ⟨second, s, sbytes⟩ := Text.append middle colon
    (by rw [mbytes, fbytes, hbytes]; simp only [List.length_append]; omega)
  obtain ⟨token, _, t, rfl, tSpec⟩ := push_number second r.counter
    (by rw [sbytes, mbytes, fbytes, hbytes]; simp only [List.length_append]; omega)
  have exactRun : freshness.Revision.to_token r = .ok token := by
    simp [freshness.Revision.to_token, alloc.string.String.from_str, alloc.string.String.deref,
      alloc.string.String.as_str, h, f, m, s, t, version, colon]
  exact ⟨token, token, exactRun, rfl, fun out => by
    simpa [TokenBytes, sbytes, mbytes, fbytes, hbytes, version, colon] using tSpec out⟩

#print axioms push_number
#print axioms revision_to_token
end AuthzProof.FreshnessComplete
