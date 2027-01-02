module
public import AuthzProof.JsonDecimal
public import AuthzProof.JsonDouble

/-! Exactly which decimal spellings are too large for a double. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do

set_option linter.deprecated.syntax false

namespace AuthzProof.JsonOverflow
open Triple JsonDigits JsonRules JsonDecimal

/-- The smallest magnitude that rounds, ties to even, past the largest finite double. -/
def limit : Nat := 2 ^ 1024 - 2 ^ 970

/-- An exponent marker is followed by a digit. A text without one is no number. -/
def ExponentWritten (raw : Bytes) : Prop :=
  begins exponentMark (afterFraction raw) = true →
    let signed := past exponentMark (afterFraction raw)
    run (if begins (· == 45) signed then past (· == 45) signed else past (· == 43) signed) ≠ []

/-- The magnitude written is at least the limit. -/
def Overflows (raw : Bytes) : Prop :=
  ExponentWritten raw ∧
    limit * 10 ^ ((fraction raw).length + (-exponent raw).toNat) ≤
      number (whole raw ++ fraction raw) * 10 ^ (exponent raw).toNat

/-! ## Comparing digit by digit -/

theorem pow_pos (n : Nat) : 0 < 10 ^ n := Nat.pow_pos (by decide)

/-- Rows of digits read as fractions of one place value. -/
def AtLeast (t l : Bytes) : Prop := number t * 10 ^ l.length ≤ number l * 10 ^ t.length

theorem number_zero_row (n : Nat) : number (List.replicate n ⟨48, by decide⟩) = 0 :=
  number_zeros fun b h => by rw [(List.mem_replicate.mp h).2]

theorem atLeast_pad (t l : Bytes) (n : Nat) :
    AtLeast (t ++ List.replicate n ⟨48, by decide⟩) l ↔ AtLeast t l := by
  unfold AtLeast
  rw [number_append, number_zero_row, List.length_append, List.length_replicate, Nat.pow_add, Nat.add_zero,
    Nat.mul_right_comm, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right_iff (pow_pos n)

theorem atLeast_split {a b c d : Bytes} (same : a.length = c.length) :
    AtLeast (c ++ d) (a ++ b) ↔
      (number c * 10 ^ d.length + number d) * 10 ^ b.length ≤ (number a * 10 ^ b.length + number b) * 10 ^ d.length := by
  unfold AtLeast
  rw [number_append, number_append, List.length_append, List.length_append, same, Nat.pow_add, Nat.pow_add,
    Nat.mul_comm (10 ^ c.length), ← Nat.mul_assoc, Nat.mul_comm (10 ^ c.length), ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right_iff (pow_pos _)

theorem atLeast_more {a b c d : Bytes} (same : a.length = c.length) (digits : Digits d)
    (more : number c < number a) : AtLeast (c ++ d) (a ++ b) := by
  rw [atLeast_split same]
  have small := number_lt digits
  calc _ ≤ ((number c + 1) * 10 ^ d.length) * 10 ^ b.length := by
        apply Nat.mul_le_mul_right; rw [Nat.succ_mul]; omega
    _ ≤ (number a * 10 ^ d.length) * 10 ^ b.length := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ more)
    _ = (number a * 10 ^ b.length) * 10 ^ d.length := Nat.mul_right_comm _ _ _
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

theorem atLeast_less {a b c d : Bytes} (same : a.length = c.length) (digits : Digits b)
    (less : number a < number c) : ¬ AtLeast (c ++ d) (a ++ b) := by
  rw [atLeast_split same, Nat.not_le]
  have small := number_lt digits
  calc _ < ((number a + 1) * 10 ^ b.length) * 10 ^ d.length := by
        apply Nat.mul_lt_mul_of_pos_right _ (pow_pos _); rw [Nat.succ_mul]; omega
    _ ≤ (number c * 10 ^ b.length) * 10 ^ d.length := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ less)
    _ = (number c * 10 ^ d.length) * 10 ^ b.length := Nat.mul_right_comm _ _ _
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

/-- `t` with as many zeros after it as needed. -/
def padded (t : Bytes) (n : Nat) : Bytes := t ++ List.replicate n ⟨48, by decide⟩

theorem padded_digits {t : Bytes} (h : Digits t) (n : Nat) : Digits (padded t n) := by
  intro x m
  rcases List.mem_append.mp m with m | m
  · exact h x m
  · rw [(List.mem_replicate.mp m).2]; decide

theorem padded_at (t : Bytes) {k n : Nat} (h : k < n) :
    (padded t n)[k]? = some (t[k]?.getD ⟨48, by decide⟩) := by
  unfold padded
  by_cases inside : k < t.length
  · rw [List.getElem?_append_left inside, List.getElem?_eq_getElem inside]; rfl
  · rw [List.getElem?_append_right (by omega), List.getElem?_replicate_of_lt (by omega),
      List.getElem?_eq_none (by omega)]; rfl

/-- Every digit so far agrees with the limit's. -/
def Agrees (t seen : Bytes) (i : Nat) : Prop :=
  i = min seen.length t.length ∧ ∀ n, seen.length ≤ n → number seen = number ((padded t n).take seen.length)

theorem Agrees.start (t : Bytes) : Agrees t [] 0 := ⟨by simp, fun _ _ => by simp⟩

theorem take_split {l : Bytes} {k : Nat} {z} (h : l[k]? = some z) :
    l = l.take k ++ (z :: l.drop (k + 1)) := by rw [← drop_at h, List.take_append_drop]

private theorem beside {t seen rest : Bytes} {x : Std.U8} {i : Nat} (agree : Agrees t seen i) :
    ∃ c d z, z = t[seen.length]?.getD ⟨48, by decide⟩ ∧ c.length = seen.length ∧ number seen = number c ∧
      (∀ l, AtLeast t l ↔ AtLeast ((c ++ [z]) ++ d) l) ∧ (Digits t → Digits d) ∧
      seen ++ x :: rest = (seen ++ [x]) ++ rest := by
  let n := seen.length + 1
  have at' := padded_at t (k := seen.length) (n := n) (Nat.lt_succ_self _)
  refine ⟨(padded t n).take seen.length, (padded t n).drop (seen.length + 1), _, rfl, ?_, agree.2 n (Nat.le_succ _),
    fun l => ?_, fun h b m => padded_digits h n b (List.mem_of_mem_drop m), by simp⟩
  · simp [padded, n]; omega
  · rw [← atLeast_pad t l n, List.append_assoc]
    exact iff_of_eq (congrArg (AtLeast · l) (take_split at'))

theorem Agrees.more {t seen rest : Bytes} {x : Std.U8} {i : Nat} (agree : Agrees t seen i) (digits : Digits t)
    (h : (t[seen.length]?.getD ⟨48, by decide⟩).val - 48 < x.val - 48) : AtLeast t (seen ++ x :: rest) := by
  obtain ⟨c, d, z, hz, same, eq, iff', ds, split⟩ := beside (x := x) (rest := rest) agree
  rw [iff', split]
  refine atLeast_more (by simp [same]) (ds digits) ?_
  rw [number_push, number_push, eq, hz]; omega

theorem Agrees.less {t seen rest : Bytes} {x : Std.U8} {i : Nat} (agree : Agrees t seen i) (digits : Digits rest)
    (h : x.val - 48 < (t[seen.length]?.getD ⟨48, by decide⟩).val - 48) : ¬ AtLeast t (seen ++ x :: rest) := by
  obtain ⟨c, d, z, hz, same, eq, iff', ds, split⟩ := beside (x := x) (rest := rest) agree
  rw [iff', split]
  refine atLeast_less (by simp [same]) digits ?_
  rw [number_push, number_push, eq, hz]; omega

theorem Agrees.push {t seen : Bytes} {x : Std.U8} {i j : Nat} (agree : Agrees t seen i)
    (h : x.val - 48 = (t[seen.length]?.getD ⟨48, by decide⟩).val - 48) (next : j = min (seen.length + 1) t.length) :
    Agrees t (seen ++ [x]) j := by
  refine ⟨by simpa using next, fun n le => ?_⟩
  have le : seen.length + 1 ≤ n := by simpa using le
  rw [List.length_append, List.length_singleton, List.take_add_one, padded_at t le, Option.toList_some,
    number_push, number_push, agree.2 n (by omega), h]

/-- Digits that agree throughout reach the limit exactly when they cover it. -/
theorem Agrees.whole {t l : Bytes} {i : Nat} (agree : Agrees t l i) (tail : ∀ k, k < t.length → 0 < number (t.drop k)) :
    AtLeast t l ↔ i = t.length := by
  have := atLeast_split (a := l) (b := []) (c := (padded t l.length).take l.length)
    (d := (padded t l.length).drop l.length) (by simp [padded])
  rw [List.take_append_drop, List.append_nil, padded, atLeast_pad, ← padded, ← agree.2 _ (Nat.le_refl _)] at this
  rw [this, agree.1]
  have nil : number [] = 0 := rfl
  simp only [List.length_nil, Nat.pow_zero, Nat.mul_one, nil, Nat.add_zero]
  by_cases h : l.length < t.length
  · have pos := tail _ h
    have : number ((padded t l.length).drop l.length) ≠ 0 := by
      rw [padded, List.drop_append_of_le_length (by omega), number_append]
      have := Nat.mul_pos pos (pow_pos (List.replicate l.length (⟨48, by decide⟩ : Std.U8)).length)
      omega
    omega
  · have : number ((padded t l.length).drop l.length) = 0 := by
      rw [padded, List.drop_append, List.drop_eq_nil_iff.mpr (by omega), List.nil_append, List.drop_replicate]
      exact number_zero_row _
    omega

/-- What comparing a further row of digits settles. -/
structure Compared (t seen row : Bytes) (r : Std.U8 × Std.Usize) : Prop where
  same : r.1.val = 0 → Agrees t (seen ++ row) r.2.val
  more : r.1.val = 1 → ∀ rest, AtLeast t (seen ++ row ++ rest)
  less : ¬ r.1.val = 0 → ¬ r.1.val = 1 → ∀ rest, Digits rest → ¬ AtLeast t (seen ++ row ++ rest)

theorem compare_one (digit : Std.U8) (i : Std.Usize) (t : Slice Std.U8) (seen : Bytes) :
    ⦃⌜t.val.length < 2 ^ 40 ∧ Digits t.val ∧ Agrees t.val seen i.val⌝⦄
    request.json.compare_over_threshold digit i t
    ⦃⇓ r => ⌜∀ x : Std.U8, digit.val = x.val - 48 → Compared t.val seen [x] r⌝⦄ := by
  refine total_iff.mpr fun ⟨short, all, agree⟩ => total (P := True) ?_ trivial
  have digit' : ∀ (i : Nat) x, t.val[i]? = some x → 48 ≤ x.val ∧ x.val ≤ 57 := fun _ _ => all.at
  have place := agree.1
  have ended : t.val.length ≤ i.val → t.val[seen.length]? = none := fun h => List.getElem?_eq_none (by omega)
  have here : i.val < t.val.length → seen.length = i.val := by omega
  unfold request.json.compare_over_threshold
  mvcgen
  all_goals try grind
  all_goals simp only [Primitives.uscalar_eq_iff, Primitives.uscalar_lt_iff, bne_iff_ne, ne_eq, gt_iff_lt, Decidable.not_not] at *
  all_goals
    refine fun x hx => ⟨fun h => ?_, fun h rest => ?_, fun h h' rest ds => ?_⟩
    all_goals first
      | (exfalso; revert h; decide)
      | (exfalso; revert h'; decide)
      | (exact agree.push (by grind) (by grind))
      | (rw [List.append_assoc]; exact agree.more all (by grind))
      | (rw [List.append_assoc]; exact agree.less ds (by grind))

theorem compare_exact (raw : Slice Std.U8) (start stop i : Std.Usize) (t : Slice Std.U8) (seen row : Bytes) :
    ⦃⌜start.val ≤ stop.val ∧ stop.val ≤ raw.val.length ∧ (raw.val.take stop.val).drop start.val = row ∧
      Digits row ∧ raw.val.length < 2 ^ 40 ∧ t.val.length < 2 ^ 40 ∧ Digits t.val ∧ Agrees t.val seen i.val⌝⦄
    request.json.compare_threshold_digits raw start stop i t
    ⦃⇓ r => ⌜Compared t.val seen row r⌝⦄ := by
  refine total_iff.mpr fun ⟨le, room, is, digits, few, short, all, agree⟩ => total (P := True) ?_ trivial
  exact loop_total (body := fun (s : Std.Usize × Std.Usize) =>
      request.json.compare_threshold_digits_loop.body raw stop t s.1 s.2)
    (fun s => s.2.val ≤ stop.val ∧ ∃ done, row = done ++ (raw.val.take stop.val).drop s.2.val ∧
      Agrees t.val (seen ++ done) s.1.val) (fun s => stop.val - s.2.val) _
    (by
      rintro ⟨i, p⟩ ⟨inside, done, split, agree⟩
      dsimp only at *
      have := stop.bound
      have read : ∀ x, raw.val[p.val]? = some x → p.val < stop.val →
          row = done ++ x :: (raw.val.take stop.val).drop (p.val + 1) := fun x h lt => by
        rw [split, drop_at (x := x) (by rw [List.getElem?_take_of_lt lt, h])]
      have digit : ∀ x, raw.val[p.val]? = some x → p.val < stop.val → 48 ≤ x.val ∧ x.val ≤ 57 :=
        fun x h lt => digits x (by rw [read x h lt]; simp)
      have settle : ∀ x (r : Std.U8 × Std.Usize), raw.val[p.val]? = some x → p.val < stop.val → ¬ r.1.val = 0 →
          Compared t.val (seen ++ done) [x] r → Compared t.val seen row r := fun x r h lt no c => by
        have eq := read x h lt
        refine ⟨fun e => (no e).elim, fun e rest => ?_, fun _ e rest ds => ?_⟩
        · rw [eq]; simpa using c.more e ((raw.val.take stop.val).drop (p.val + 1) ++ rest)
        · rw [eq]
          simpa using c.less no e ((raw.val.take stop.val).drop (p.val + 1) ++ rest) (fun b m => by
            rcases List.mem_append.mp m with m | m
            · exact digits b (by rw [eq]; simp [m])
            · exact ds b m)
      have finish : ¬ p.val < stop.val → Compared t.val seen row (⟨0, by decide⟩, i) := fun h => by
        have : row = done := by rw [split, List.drop_eq_nil_iff.mpr (by simp; omega)]; simp
        exact ⟨fun _ => this ▸ agree, fun h => absurd (show (0 : Nat) = 1 from h) (by decide), fun h => (h rfl).elim⟩
      have lt : p < stop → p.val < stop.val := id
      have one := fun digit => compare_one digit i t (seen ++ done)
      unfold request.json.compare_threshold_digits_loop.body
      mvcgen [one, -JsonDouble.compare_over_threshold_spec]
      all_goals first
        | exact ⟨short, all, agree⟩
        | exact finish (by assumption)
        | grind
        | exact settle _ _ (by assumption) (lt (by assumption)) (by simp_all [Primitives.uscalar_eq_iff])
            ((by assumption : ∀ x : Std.U8, _ → Compared t.val (seen ++ done) [x] _) _ (by assumption))
        | skip
      rename_i below x atx _ hd r zero c q hq
      refine ⟨⟨by have := lt below; omega, done ++ [x], ?_, ?_⟩, by have := lt below; omega⟩
      · rw [read x atx (lt below), hq]; simp
      · rw [← List.append_assoc]
        exact (c x hd).same (by simpa [Primitives.uscalar_eq_iff] using zero))
    (i, start) ⟨le, [], by simp [is], by simpa using agree⟩ (by have := agree.1; have := stop.bound; have := start.bound; simp only [LoopBound.steps]; grind)

/-! ## The parts of a number -/

/-- The bytes between two places. -/
structure Row (raw : Slice Std.U8) (a b : Std.Usize) (l : Bytes) : Prop where
  le : a.val ≤ b.val
  room : b.val ≤ raw.val.length
  is : (raw.val.take b.val).drop a.val = l

theorem Row.length {raw a b l} (h : Row raw a b l) : l.length = b.val - a.val := by
  have := h.room; rw [← h.is]; simp; omega

theorem Row.empty {raw : Slice Std.U8} {a : Std.Usize} (h : a.val ≤ raw.val.length) : Row raw a a [] :=
  ⟨Nat.le_refl _, h, List.drop_eq_nil_iff.mpr (by simp; omega)⟩

theorem run_exact (raw : Slice Std.U8) (start : Std.Usize) (short : Short raw) (le : start.val ≤ raw.val.length) :
    ⦃⌜True⌝⦄ request.json.scan_digit_run_loop raw start
    ⦃⇓ r => ⌜Row raw start r (run (raw.val.drop start.val)) ∧
      raw.val.drop r.val = digits (raw.val.drop start.val)⌝⦄ := by
  have walk : ⦃⌜True⌝⦄ request.json.scan_digit_run_loop raw start
      ⦃⇓ r => ⌜r.val = start.val + (run (raw.val.drop start.val)).length⌝⦄ :=
    loop_total (body := fun i => request.json.scan_digit_run_loop.body raw i)
      (fun i => i.val ≤ raw.val.length ∧
        i.val + (run (raw.val.drop i.val)).length = start.val + (run (raw.val.drop start.val)).length)
      (fun i => raw.val.length - i.val) _
      (by
        rintro i ⟨inside, place⟩
        have none : raw.val.length ≤ i.val → run (raw.val.drop i.val) = [] := fun h => by
          rw [List.drop_eq_nil_iff.mpr h]; rfl
        have yes : ∀ x : Std.U8, raw.val[i.val]? = some x → 48 ≤ x.val ∧ x.val ≤ 57 →
            run (raw.val.drop i.val) = x :: run (raw.val.drop (i.val + 1)) := fun x h d => by
          rw [drop_at h, run_yes d]
        have no : ∀ x : Std.U8, raw.val[i.val]? = some x → ¬ (48 ≤ x.val ∧ x.val ≤ 57) →
            run (raw.val.drop i.val) = [] := fun x h d => by
          rw [drop_at h, run_no d]
        unfold request.json.scan_digit_run_loop.body
        mvcgen <;> grind)
      start ⟨le, rfl⟩ (by simp only [LoopBound.steps]; grind)
  refine total_iff.mpr fun _ => ?_
  obtain ⟨r, e, h⟩ := total walk trivial
  have few := run_length_le (raw.val.drop start.val)
  rw [List.length_drop] at few
  refine ⟨r, e, ⟨by omega, by omega, ?_⟩, ?_⟩
  · rw [List.drop_take, h, Nat.add_sub_cancel_left]
    conv => lhs; arg 2; rw [← run_append_digits (raw.val.drop start.val)]
    simp
  · rw [h, digits_drop, List.drop_drop]

theorem exponent_run_exact (raw : Slice Std.U8) (start : Std.Usize) (short : Short raw)
    (le : start.val ≤ raw.val.length) :
    ⦃⌜True⌝⦄ request.json.scan_float_exponent raw start
    ⦃⇓ r => ⌜(r.1 = true ↔ run (raw.val.drop start.val) ≠ []) ∧ 0 ≤ r.2.val ∧ r.2.val < 100000000 ∧
      Saturated r.2.val (number (run (raw.val.drop start.val)))⌝⦄ :=
  loop_total (body := fun (s : Std.Usize × Bool × Std.I64) =>
      request.json.scan_float_exponent_loop.body raw s.1 s.2.1 s.2.2)
    (fun s => s.1.val ≤ raw.val.length ∧ 0 ≤ s.2.2.val ∧ s.2.2.val < 100000000 ∧
      ∃ seen, (s.2.1 = true ↔ seen ≠ []) ∧ run (raw.val.drop start.val) = seen ++ run (raw.val.drop s.1.val) ∧
        Saturated s.2.2.val (number seen))
    (fun s => raw.val.length - s.1.val) _
    (by
      rintro ⟨i, any, e⟩ ⟨inside, low, high, seen, some, all, near⟩
      dsimp only at *
      have none : raw.val.length ≤ i.val → run (raw.val.drop i.val) = [] := fun h => by
        rw [List.drop_eq_nil_iff.mpr h]; rfl
      have yes : ∀ x : Std.U8, raw.val[i.val]? = .some x → 48 ≤ x.val ∧ x.val ≤ 57 →
          run (raw.val.drop start.val) = (seen ++ [x]) ++ run (raw.val.drop (i.val + 1)) := fun x h d => by
        rw [all, drop_at h, run_yes d]; simp
      have no : ∀ x : Std.U8, raw.val[i.val]? = .some x → ¬ (48 ≤ x.val ∧ x.val ≤ 57) →
          run (raw.val.drop i.val) = [] := fun x h d => by
        rw [drop_at h, run_no d]
      have push := number_push seen
      unfold Saturated at *
      unfold request.json.scan_float_exponent_loop.body json.scalar.max_exponent
      mvcgen
      all_goals first
        | grind [signed_val]
        | (obtain ⟨x, atx⟩ : ∃ x, raw.val[i.val]? = .some x := ⟨_, by assumption⟩
           have here := yes x (by assumption) (by grind) (by grind)
           have push := push x
           refine ⟨⟨by grind [signed_val], by grind [signed_val], by grind [signed_val], seen ++ [x], by simp,
             by simp_all, ?_⟩, by grind [signed_val]⟩
           grind [signed_val]))
    (start, false, ⟨0, by decide⟩) ⟨le, by simp, by simp, [], by simp, by simp, .inl (by simp [number])⟩
    (by simp only [LoopBound.steps]; grind)

theorem zeros_exact (raw : Slice Std.U8) (start stop : Std.Usize) {l : Bytes} (row : Row raw start stop l) :
    ⦃⌜True⌝⦄ request.json.skip_zero_digits raw start stop
    ⦃⇓ r => ⌜start.val ≤ r.val ∧ r.val ≤ stop.val ∧ ∃ zeros rest, l = zeros ++ rest ∧ Row raw r stop rest ∧
      zeros.length = r.val - start.val ∧ (∀ b ∈ zeros, b.val = 48) ∧
      ∀ b t, rest = b :: t → b.val ≠ 48⌝⦄ :=
  loop_total (body := fun i => request.json.skip_zero_digits_loop.body raw stop i)
    (fun r => start.val ≤ r.val ∧ r.val ≤ stop.val ∧ ∃ zeros, l = zeros ++ (raw.val.take stop.val).drop r.val ∧
      zeros.length = r.val - start.val ∧ ∀ b ∈ zeros, b.val = 48) (fun i => stop.val - i.val) _
    (by
      rintro i ⟨lo, hi, zeros, split, count, all⟩
      have := stop.bound
      have room := row.room
      have at' : ∀ x, raw.val[i.val]? = some x → i.val < stop.val →
          (raw.val.take stop.val).drop i.val = x :: (raw.val.take stop.val).drop (i.val + 1) := fun x h lt =>
        drop_at (by rw [List.getElem?_take_of_lt lt, h])
      have ended : ¬ i.val < stop.val → (raw.val.take stop.val).drop i.val = [] := fun h =>
        List.drop_eq_nil_iff.mpr (by simp; omega)
      unfold request.json.skip_zero_digits_loop.body
      mvcgen
      · grind
      · grind
      · rename_i lt x is atx r hr
        have lt : i.val < stop.val := lt
        refine ⟨⟨by omega, by omega, zeros ++ [x], ?_, by simp; omega, ?_⟩, by omega⟩
        · rw [split, at' x atx lt, hr]; simp
        · intro b m
          rcases List.mem_append.mp m with m | m
          · exact all b m
          · rw [List.mem_singleton.mp m]; exact congrArg UScalar.val is
      · rename_i lt x isnt atx
        refine ⟨lo, hi, zeros, _, split, ⟨hi, room, rfl⟩, count, all, fun b t e => ?_⟩
        rw [at' x atx lt] at e
        cases e
        exact fun e => isnt (UScalar.val_inj e)
      · rename_i no
        exact ⟨lo, hi, zeros, _, split, ⟨hi, room, rfl⟩, count, all, fun b t e => by rw [ended no] at e; cases e⟩)
    start ⟨Nat.le_refl _, row.le, [], by simp [row.is], by simp⟩
    (by have := stop.bound; have := start.bound; simp only [LoopBound.steps]; grind)

/-- An exponent read is exact, or beyond the cap on the same side. -/
def Near (e : Int) (raw : Bytes) : Prop :=
  e = exponent raw ∨ (10000000 ≤ e ∧ 10000000 ≤ exponent raw) ∨ (e ≤ -10000000 ∧ exponent raw ≤ -10000000)

structure PartsOf (raw : Slice Std.U8) (p : request.json.DoubleParts) : Prop where
  whole : Row raw p.int_start p.int_end (whole raw.val)
  part : Row raw p.frac_start p.frac_end (fraction raw.val)
  valid : p.valid = true ↔ ExponentWritten raw.val
  near : p.valid = true → Near p.exponent.val raw.val
  low : -100000000 < p.exponent.val
  high : p.exponent.val < 100000000

set_option maxHeartbeats 4000000 in
theorem parts_exact (raw : Slice Std.U8) (short : Short raw) (full : 0 < raw.val.length) :
    ⦃⌜True⌝⦄ request.json.json_double_parts raw ⦃⇓ p => ⌜PartsOf raw p⌝⦄ := by
  have len : raw.len.val = raw.val.length := by simp
  unfold request.json.json_double_parts
  extract_lets -underBinder +onlyGivenNames n
  have hn : n.val = raw.val.length := by simp [n]
  refine cut (fun b => raw.val[0]? = some b) (by steps) fun head at0 => ?_
  share signed every : (fun p : Std.Usize => p.val ≤ 1 ∧ raw.val.drop p.val = unsignedPart raw.val) =>
    (PartsOf raw)
  · have start : raw.val = raw.val.drop 0 := rfl
    refine arms (fun minus => ?_) fun plus => ?_
    · have v : head.val = 45 := congrArg UScalar.val minus
      exact every _ ⟨by simp, by simpa [unsignedPart] using (past_yes (p := (· == 45)) at0 (by simp [v])).symm⟩
    · have v : head.val ≠ 45 := fun e => plus (UScalar.val_inj e)
      exact every _ ⟨by simp, by simpa [unsignedPart] using (past_no (p := (· == 45)) at0 (by simp [v])).symm⟩
  rintro a ⟨small, rest⟩
  tidy
  refine cut (fun i => Row raw a i (whole raw.val) ∧ raw.val.drop i.val = afterWhole raw.val) (by
    have h := run_exact raw a short (by omega)
    rw [rest] at h
    exact h) fun i ⟨whole, rest⟩ => ?_
  have inside := whole.room
  share fraction every : (fun r : Std.Usize × Std.Usize => Row raw r.2 r.1 (JsonDecimal.fraction raw.val) ∧
    raw.val.drop r.1.val = afterFraction raw.val) => (PartsOf raw)
  · have noDot (no : begins (· == 46) (afterWhole raw.val) = false) :
        ⦃⌜True⌝⦄ fraction (i, i) ⦃⇓ r => ⌜PartsOf raw r⌝⦄ := by
      refine every _ ⟨?_, ?_⟩
      · simpa [JsonDecimal.fraction, no] using Row.empty inside
      · simp [afterFraction, no, rest]
    refine arms (fun more => ?_) fun none => noDot (rest ▸ begins_end _ (by grind))
    have more : i.val < raw.val.length := by grind
    refine cut (fun b => raw.val[i.val]? = some b) (by steps) fun dot atDot => ?_
    refine arms (fun yes => ?_) fun no => noDot (by
      rw [← rest, begins_at _ atDot]; simpa using fun e => no (UScalar.val_inj e))
    have v : dot.val = 46 := congrArg UScalar.val yes
    have here : begins (· == 46) (afterWhole raw.val) = true := by rw [← rest, begins_at _ atDot]; simp [v]
    have after : past (· == 46) (afterWhole raw.val) = raw.val.drop (i.val + 1) := by
      rw [← rest, past_yes atDot (by simp [v])]
    refine cut (fun x : Std.Usize => x.val = i.val + 1) (by steps) fun x hx => ?_
    refine cut (fun r => Row raw x r (JsonDecimal.fraction raw.val) ∧ raw.val.drop r.val = afterFraction raw.val) ?_
      fun j h => every _ h
    have := run_exact raw x short (by omega)
    simpa only [JsonDecimal.fraction, afterFraction, here, after, hx, ite_true] using this
  rintro ⟨i, first⟩ ⟨part, rest⟩
  dsimp only at part rest
  have inside := part.room
  tidy
  have noMark (no : begins exponentMark (afterFraction raw.val) = false) :
      PartsOf raw { int_start := a, int_end := _, frac_start := first, frac_end := i, exponent := ⟨0, by decide⟩, valid := true } :=
    ⟨whole, part, by simp [ExponentWritten, no], fun _ => .inl (by simp [JsonDecimal.exponent, no]), by simp, by simp⟩
  refine arms (fun more => ?_) fun none => total_iff.mpr fun _ => ⟨_, rfl, noMark (rest ▸ begins_end _ (by grind))⟩
  have more : i.val < raw.val.length := by grind
  refine cut (fun b => raw.val[i.val]? = some b) (by steps) fun mark atMark => ?_
  refine arms (fun is => ?lower) fun not101 => arms (fun is => ?upper) fun not69 => total_iff.mpr fun _ => ⟨_, rfl, noMark ?_⟩
  rotate_left 2
  · rw [← rest, begins_at _ atMark]
    have a : mark.val ≠ 101 := fun e => not101 (UScalar.val_inj e)
    have b : mark.val ≠ 69 := fun e => not69 (UScalar.val_inj e)
    simp [exponentMark, a, b]
  case lower | upper =>
    have yes : exponentMark mark.val = true := by rw [is]; decide
    have here : begins exponentMark (afterFraction raw.val) = true := by rw [← rest, begins_at _ atMark, yes]
    have after : past exponentMark (afterFraction raw.val) = raw.val.drop (i.val + 1) := by
      rw [← rest, past_yes atMark yes]
    refine cut (fun x : Std.Usize => x.val = i.val + 1) (by steps) fun x hx => ?_
    have written : JsonDecimal.exponent raw.val =
          if begins (· == 45) (raw.val.drop x.val) then
            -(number (run (past (· == 45) (raw.val.drop x.val))) : Int)
          else (number (run (past (· == 43) (raw.val.drop x.val))) : Int) := by
      rw [hx, ← after]
      simp only [JsonDecimal.exponent, here, ite_true]
    have digitsWritten : ExponentWritten raw.val ↔
        run (if begins (· == 45) (raw.val.drop x.val) then past (· == 45) (raw.val.drop x.val)
          else past (· == 43) (raw.val.drop x.val)) ≠ [] := by
      rw [hx, ← after]
      simp only [ExponentWritten, here, true_implies]
    share from' every : (fun p : Std.Usize × Bool => p.1.val ≤ raw.val.length ∧
        begins (· == 45) (raw.val.drop x.val) = p.2 ∧
        (if p.2 then past (· == 45) (raw.val.drop x.val) else past (· == 43) (raw.val.drop x.val)) =
          raw.val.drop p.1.val) => (PartsOf raw)
    · refine arms (fun more' => ?_) fun none => ?_
      · have more' : x.val < raw.val.length := by grind
        refine cut (fun b => raw.val[x.val]? = some b) (by steps) fun sign atSign => ?_
        refine arms (fun plus => ?_) fun noPlus => arms (fun minus => ?_) fun noMinus => ?_
        · subst plus
          tidy
          refine arms (fun h => absurd h (by decide)) fun _ => ?_
          refine cut (fun b : Bool => b = false) (total_iff.mpr fun _ => ⟨_, rfl, rfl⟩) fun b hb => ?_
          subst hb
          refine cut (fun y : Std.Usize => y.val = x.val + 1) (by steps) fun y hy => ?_
          exact every (y, false) ⟨by simp only [hy]; omega, by rw [begins_at _ atSign]; rfl, by
            simp only [hy]; exact show past (· == 43) _ = _ from past_yes atSign rfl⟩
        · subst minus
          tidy
          refine arms (fun _ => ?_) fun h => absurd trivial h
          refine cut (fun b : Bool => b = true) (total_iff.mpr fun _ => ⟨_, rfl, rfl⟩) fun b hb => ?_
          subst hb
          refine cut (fun y : Std.Usize => y.val = x.val + 1) (by steps) fun y hy => ?_
          exact every (y, true) ⟨by simp only [hy]; omega, by rw [begins_at _ atSign]; rfl, by
            simp only [hy]; exact show past (· == 45) _ = _ from past_yes atSign rfl⟩
        · have v : sign.val ≠ 45 := fun e => noMinus (UScalar.val_inj e)
          have w : sign.val ≠ 43 := fun e => noPlus (UScalar.val_inj e)
          exact every (x, false) ⟨by simp only; omega, by rw [begins_at _ atSign]; simp [v],
            show past (· == 43) _ = _ from past_no atSign (by simp [w])⟩
      · have none : raw.val.length ≤ x.val := by grind
        exact every (x, false) ⟨by simp only; omega, begins_end _ none, show past (· == 43) _ = _ from past_end _ none⟩
    rintro ⟨j, negated⟩ ⟨inside', sign, spot⟩
    dsimp only at inside' sign spot
    tidy
    refine cut _ (exponent_run_exact raw j short inside') fun ⟨any, e⟩ he => ?_
    obtain ⟨some, e0, e1, near⟩ := he
    dsimp only at some e0 e1 near
    unfold Saturated at near
    rw [sign] at written digitsWritten
    rw [spot, ← some] at digitsWritten
    tidy
    refine arms (fun h => ?_) fun h => total_iff.mpr fun _ => ⟨_, rfl, whole, part, ?_, ?_, by simp, by simp⟩
    · refine arms (fun neg => ?_) fun pos => total_iff.mpr fun _ => ⟨_, rfl, whole, part, ?_, fun _ => ?_, ?_, ?_⟩
      · subst neg
        simp only [ite_true] at spot written
        rw [spot] at written
        refine cut (fun z : Std.I64 => z.val = -e.val) (by steps) fun z hz => ?_
        refine total_iff.mpr fun _ => ⟨_, rfl, whole, part, ?_, fun _ => ?_, ?_, ?_⟩
        · simpa [h] using digitsWritten
        · unfold Near; dsimp only; omega
        · dsimp only; omega
        · dsimp only; omega
      · simpa [h] using digitsWritten
      · have plus : negated = false := by simpa using pos
        subst plus
        simp only [Bool.false_eq_true, ite_false] at spot written
        rw [spot] at written
        unfold Near; dsimp only; omega
      · dsimp only; omega
      · dsimp only; omega
    · simpa [h] using digitsWritten
    · simp

/-! ## The size of a number -/

set_option exponentiation.threshold 2000

theorem limit_low : 10 ^ 308 ≤ limit := by decide +kernel
theorem limit_high : limit ≤ 10 ^ 309 := by decide +kernel

theorem scale_large {n L F : Nat} {e : Int} (big : 10 ^ (L - 1) ≤ n) (some : 0 < L)
    (h : 308 < (L : Int) - 1 - F + e) : limit * 10 ^ (F + (-e).toNat) ≤ n * 10 ^ e.toNat :=
  calc _ ≤ 10 ^ 309 * 10 ^ (F + (-e).toNat) := Nat.mul_le_mul_right _ limit_high
    _ = 10 ^ (309 + (F + (-e).toNat)) := (Nat.pow_add ..).symm
    _ ≤ 10 ^ (L - 1 + e.toNat) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 10 ^ (L - 1) * 10 ^ e.toNat := Nat.pow_add ..
    _ ≤ _ := Nat.mul_le_mul_right _ big

theorem scale_small {n L F : Nat} {e : Int} (few : n < 10 ^ L) (h : (L : Int) - 1 - F + e < 308) :
    ¬ limit * 10 ^ (F + (-e).toNat) ≤ n * 10 ^ e.toNat := Nat.not_le.mpr <|
  calc _ < 10 ^ L * 10 ^ e.toNat := Nat.mul_lt_mul_of_pos_right few (pow_pos _)
    _ = 10 ^ (L + e.toNat) := (Nat.pow_add ..).symm
    _ ≤ 10 ^ (308 + (F + (-e).toNat)) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 10 ^ 308 * 10 ^ (F + (-e).toNat) := Nat.pow_add ..
    _ ≤ _ := Nat.mul_le_mul_right _ limit_low

theorem scale_level {n L F : Nat} {e : Int} (h : (L : Int) - 1 - F + e = 308) :
    limit * 10 ^ (F + (-e).toNat) ≤ n * 10 ^ e.toNat ↔ limit * 10 ^ L ≤ n * 10 ^ 309 := by
  have places : e.toNat + L = 309 + (F + (-e).toNat) := by omega
  generalize F + (-e).toNat = a at places
  rw [← Nat.mul_le_mul_right_iff (pow_pos L), Nat.mul_assoc n, ← Nat.pow_add, places, Nat.pow_add,
    ← Nat.mul_assoc n, Nat.mul_right_comm]
  exact Nat.mul_le_mul_right_iff (pow_pos _)

/-- The digits from the first that is not zero, and where they stand. -/
structure Significant (raw sig : Bytes) : Prop where
  digits : Digits sig
  value : number (whole raw ++ fraction raw) = number sig
  big : 10 ^ (sig.length - 1) ≤ number sig
  some : 0 < sig.length

theorem Significant.of {raw zeros sig : Bytes} {b : Std.U8} {t} (all : whole raw ++ fraction raw = zeros ++ sig)
    (zero : ∀ b ∈ zeros, b.val = 48) (is : sig = b :: t) (head : b.val ≠ 48) : Significant raw sig := by
  have digits : Digits (whole raw ++ fraction raw) := by
    intro b m
    rcases List.mem_append.mp m with m | m
    · exact run_digits _ b m
    · unfold fraction at m
      split at m
      · exact run_digits _ b m
      · simp at m
  have digits : Digits sig := fun b m => digits b (by rw [all]; simp [m])
  refine ⟨digits, ?_, ?_, by simp [is]⟩
  · rw [all, number_append, number_zeros zero]; simp
  · subst is
    have := digits b (by simp)
    simpa using number_ge (l := t) (b := b) (by omega)

/-- The number is judged by its leading place, then digit by digit. -/
theorem Significant.judge {raw sig : Bytes} {e eff : Int} (s : Significant raw sig) (written : ExponentWritten raw)
    (near : Near e raw) (short : raw.length ≤ 8388608) (few : sig.length ≤ raw.length + (fraction raw).length)
    (few' : (fraction raw).length ≤ raw.length) (place : eff = (sig.length : Int) - 1 - (fraction raw).length + e) :
    (308 < eff → Overflows raw) ∧ (eff < 308 → ¬ Overflows raw) ∧
    (eff = 308 → (Overflows raw ↔ limit * 10 ^ sig.length ≤ number sig * 10 ^ 309)) := by
  unfold Overflows
  rw [s.value]
  have some := s.some
  refine ⟨fun h => ⟨written, scale_large s.big some ?_⟩, fun h over => scale_small (number_lt s.digits) ?_ over.2,
    fun h => (and_iff_right written).trans (scale_level ?_)⟩ <;>
  · rcases near with h | ⟨_, _⟩ | ⟨_, _⟩ <;> omega

theorem Overflows.zero {raw : Bytes} (h : ∀ b ∈ whole raw ++ fraction raw, b.val = 48) : ¬ Overflows raw := by
  intro over
  have := over.2
  rw [number_zeros h, Nat.zero_mul] at this
  exact absurd (Nat.mul_pos (Nat.lt_of_lt_of_le (pow_pos 308) limit_low) (pow_pos _)) (Nat.not_lt.mpr this)

/-- The digits of the limit, as the code writes them. -/
structure LimitText (t : Slice Std.U8) : Prop where
  digits : Digits t.val
  length : t.val.length = 309
  value : number t.val = limit
  tail : ∀ k, k < t.val.length → 0 < number (t.val.drop k)

theorem number_pos {l : Bytes} {b : Std.U8} (m : b ∈ l) (h : 49 ≤ b.val) : 0 < number l := by
  induction l with
  | nil => simp at m
  | cons x l ih =>
    rw [number_cons]
    rcases List.mem_cons.mp m with rfl | m
    · have := Nat.mul_pos (show 0 < b.val - 48 by omega) (pow_pos l.length); omega
    · have := ih m; omega

theorem compared_code {t row seen : Bytes} {r : Std.U8 × Std.Usize} {rest : Bytes} (c : Compared t seen row r)
    (digits : Digits rest) (differ : r.1.val ≠ 0) :
    (decide (r.1 = ⟨1, by decide⟩) = true ↔ AtLeast t (seen ++ row ++ rest)) := by
  rw [decide_eq_true_iff, Primitives.uscalar_eq_iff]
  by_cases one : r.1.val = 1
  · exact iff_of_true one (c.more one rest)
  · exact iff_of_false one (c.less differ one rest digits)

/-- The two rows of digits are compared with the limit as one. -/
theorem settle (raw t : Slice Std.U8) (short : raw.val.length < 2 ^ 40) (text : LimitText t) {a b c d : Std.Usize}
    {l m : Bytes} (one : Row raw a b l) (two : Row raw c d m) (digits : Digits (l ++ m)) :
    ⦃⌜True⌝⦄ (do
      let (int_cmp, «at») ← request.json.compare_threshold_digits raw a b (⟨0, by decide⟩ : Std.Usize) t
      if int_cmp != (⟨0, by decide⟩ : Std.U8)
      then .ok (decide (int_cmp = (⟨1, by decide⟩ : Std.U8)))
      else
        let (frac_cmp, at1) ← request.json.compare_threshold_digits raw c d «at» t
        if frac_cmp != (⟨0, by decide⟩ : Std.U8)
        then .ok (decide (frac_cmp = (⟨1, by decide⟩ : Std.U8)))
        else let i4 := Slice.len t
             (.ok (decide (at1 = i4)) : Aeneas.Bounded.Result Bool))
    ⦃⇓ r => ⌜r = true ↔ limit * 10 ^ (l ++ m).length ≤ number (l ++ m) * 10 ^ 309⌝⦄ := by
  have small : t.val.length < 2 ^ 40 := by rw [text.length]; decide
  have means : AtLeast t.val (l ++ m) ↔ limit * 10 ^ (l ++ m).length ≤ number (l ++ m) * 10 ^ 309 := by
    unfold AtLeast; rw [text.value, text.length]
  have dl : Digits l := fun b h => digits b (by simp [h])
  have dm : Digits m := fun b h => digits b (by simp [h])
  refine cut _ (total_iff.mpr fun _ => total (compare_exact raw a b _ t [] l)
    ⟨one.le, one.room, one.is, dl, short, small, text.digits, .start _⟩) fun ⟨r, i⟩ h => ?_
  tidy
  refine arms (fun differ => total_iff.mpr fun _ => ⟨_, rfl, ?_⟩) fun same => ?_
  · rw [← means]
    exact compared_code h dm (by simpa [Primitives.uscalar_eq_iff] using differ)
  have agree := h.same (by simpa [Primitives.uscalar_eq_iff] using same)
  refine cut _ (total_iff.mpr fun _ => total (compare_exact raw c d i t l m)
    ⟨two.le, two.room, two.is, dm, short, small, text.digits, agree⟩) fun ⟨r, i⟩ h => ?_
  tidy
  refine arms (fun differ => total_iff.mpr fun _ => ⟨_, rfl, ?_⟩) fun same => total_iff.mpr fun _ => ⟨_, rfl, ?_⟩
  · rw [← means]
    simpa using compared_code (rest := []) h (by simp [Digits]) (by simpa [Primitives.uscalar_eq_iff] using differ)
  · have agree := h.same (by simpa [Primitives.uscalar_eq_iff] using same)
    rw [← means, agree.whole text.tail]
    simp [Primitives.uscalar_eq_iff]

private def limitC1 : Bytes := [⟨49, by decide⟩, ⟨55, by decide⟩, ⟨57, by decide⟩, ⟨55, by decide⟩, ⟨54, by decide⟩, ⟨57, by decide⟩, ⟨51, by decide⟩, ⟨49, by decide⟩, ⟨51, by decide⟩, ⟨52, by decide⟩, ⟨56, by decide⟩, ⟨54, by decide⟩, ⟨50, by decide⟩, ⟨51, by decide⟩, ⟨49, by decide⟩, ⟨53, by decide⟩, ⟨56, by decide⟩, ⟨48, by decide⟩, ⟨55, by decide⟩, ⟨57, by decide⟩, ⟨51, by decide⟩, ⟨55, by decide⟩, ⟨50, by decide⟩, ⟨56, by decide⟩, ⟨57, by decide⟩, ⟨55, by decide⟩, ⟨49, by decide⟩, ⟨52, by decide⟩, ⟨48, by decide⟩, ⟨53, by decide⟩, ⟨51, by decide⟩, ⟨48, by decide⟩, ⟨51, by decide⟩, ⟨52, by decide⟩, ⟨49, by decide⟩, ⟨53, by decide⟩, ⟨48, by decide⟩, ⟨55, by decide⟩, ⟨57, by decide⟩, ⟨57, by decide⟩, ⟨51, by decide⟩, ⟨52, by decide⟩, ⟨49, by decide⟩, ⟨51, by decide⟩, ⟨50, by decide⟩, ⟨55, by decide⟩, ⟨49, by decide⟩, ⟨48, by decide⟩, ⟨48, by decide⟩, ⟨51, by decide⟩, ⟨55, by decide⟩, ⟨56, by decide⟩, ⟨50, by decide⟩, ⟨54, by decide⟩, ⟨57, by decide⟩, ⟨51, by decide⟩, ⟨54, by decide⟩, ⟨49, by decide⟩, ⟨55, by decide⟩, ⟨51, by decide⟩, ⟨55, by decide⟩, ⟨55, by decide⟩, ⟨56, by decide⟩, ⟨57, by decide⟩, ⟨56, by decide⟩, ⟨48, by decide⟩, ⟨52, by decide⟩, ⟨52, by decide⟩, ⟨52, by decide⟩, ⟨57, by decide⟩, ⟨54, by decide⟩, ⟨56, by decide⟩, ⟨50, by decide⟩, ⟨57, by decide⟩, ⟨50, by decide⟩, ⟨55, by decide⟩, ⟨54, by decide⟩, ⟨52, by decide⟩, ⟨55, by decide⟩, ⟨53, by decide⟩]
private def limitC2 : Bytes := [⟨48, by decide⟩, ⟨57, by decide⟩, ⟨52, by decide⟩, ⟨54, by decide⟩, ⟨54, by decide⟩, ⟨52, by decide⟩, ⟨57, by decide⟩, ⟨48, by decide⟩, ⟨49, by decide⟩, ⟨55, by decide⟩, ⟨57, by decide⟩, ⟨55, by decide⟩, ⟨55, by decide⟩, ⟨53, by decide⟩, ⟨56, by decide⟩, ⟨55, by decide⟩, ⟨50, by decide⟩, ⟨48, by decide⟩, ⟨55, by decide⟩, ⟨48, by decide⟩, ⟨57, by decide⟩, ⟨54, by decide⟩, ⟨51, by decide⟩, ⟨51, by decide⟩, ⟨48, by decide⟩, ⟨50, by decide⟩, ⟨56, by decide⟩, ⟨54, by decide⟩, ⟨52, by decide⟩, ⟨49, by decide⟩, ⟨54, by decide⟩, ⟨54, by decide⟩, ⟨57, by decide⟩, ⟨50, by decide⟩, ⟨56, by decide⟩, ⟨56, by decide⟩, ⟨55, by decide⟩, ⟨57, by decide⟩, ⟨49, by decide⟩, ⟨48, by decide⟩, ⟨57, by decide⟩, ⟨52, by decide⟩, ⟨54, by decide⟩, ⟨53, by decide⟩, ⟨53, by decide⟩, ⟨53, by decide⟩, ⟨53, by decide⟩, ⟨52, by decide⟩, ⟨55, by decide⟩, ⟨56, by decide⟩, ⟨53, by decide⟩, ⟨49, by decide⟩, ⟨57, by decide⟩, ⟨52, by decide⟩, ⟨48, by decide⟩, ⟨52, by decide⟩, ⟨48, by decide⟩, ⟨50, by decide⟩, ⟨54, by decide⟩, ⟨51, by decide⟩, ⟨48, by decide⟩, ⟨54, by decide⟩, ⟨53, by decide⟩, ⟨55, by decide⟩, ⟨52, by decide⟩, ⟨56, by decide⟩, ⟨56, by decide⟩, ⟨54, by decide⟩, ⟨55, by decide⟩, ⟨49, by decide⟩, ⟨53, by decide⟩, ⟨48, by decide⟩, ⟨53, by decide⟩, ⟨56, by decide⟩, ⟨50, by decide⟩, ⟨48, by decide⟩, ⟨54, by decide⟩, ⟨56, by decide⟩, ⟨49, by decide⟩, ⟨57, by decide⟩]
private def limitC3 : Bytes := [⟨48, by decide⟩, ⟨56, by decide⟩, ⟨57, by decide⟩, ⟨48, by decide⟩, ⟨50, by decide⟩, ⟨48, by decide⟩, ⟨48, by decide⟩, ⟨48, by decide⟩, ⟨55, by decide⟩, ⟨48, by decide⟩, ⟨56, by decide⟩, ⟨51, by decide⟩, ⟨56, by decide⟩, ⟨51, by decide⟩, ⟨54, by decide⟩, ⟨55, by decide⟩, ⟨54, by decide⟩, ⟨50, by decide⟩, ⟨55, by decide⟩, ⟨51, by decide⟩, ⟨56, by decide⟩, ⟨53, by decide⟩, ⟨52, by decide⟩, ⟨56, by decide⟩, ⟨52, by decide⟩, ⟨53, by decide⟩, ⟨56, by decide⟩, ⟨49, by decide⟩, ⟨55, by decide⟩, ⟨55, by decide⟩, ⟨49, by decide⟩, ⟨49, by decide⟩, ⟨53, by decide⟩, ⟨51, by decide⟩, ⟨49, by decide⟩, ⟨55, by decide⟩, ⟨54, by decide⟩, ⟨52, by decide⟩, ⟨52, by decide⟩, ⟨55, by decide⟩, ⟨53, by decide⟩, ⟨55, by decide⟩, ⟨51, by decide⟩, ⟨48, by decide⟩, ⟨50, by decide⟩, ⟨55, by decide⟩, ⟨48, by decide⟩, ⟨48, by decide⟩, ⟨54, by decide⟩, ⟨57, by decide⟩, ⟨56, by decide⟩, ⟨53, by decide⟩, ⟨53, by decide⟩, ⟨53, by decide⟩, ⟨55, by decide⟩, ⟨49, by decide⟩, ⟨51, by decide⟩, ⟨54, by decide⟩, ⟨54, by decide⟩, ⟨57, by decide⟩, ⟨53, by decide⟩, ⟨57, by decide⟩, ⟨54, by decide⟩, ⟨50, by decide⟩, ⟨50, by decide⟩, ⟨56, by decide⟩, ⟨52, by decide⟩, ⟨50, by decide⟩, ⟨57, by decide⟩, ⟨49, by decide⟩, ⟨52, by decide⟩, ⟨56, by decide⟩, ⟨49, by decide⟩, ⟨57, by decide⟩, ⟨56, by decide⟩, ⟨54, by decide⟩, ⟨48, by decide⟩, ⟨56, by decide⟩, ⟨51, by decide⟩, ⟨52, by decide⟩]
private def limitC4 : Bytes := [⟨57, by decide⟩, ⟨51, by decide⟩, ⟨54, by decide⟩, ⟨52, by decide⟩, ⟨55, by decide⟩, ⟨53, by decide⟩, ⟨50, by decide⟩, ⟨57, by decide⟩, ⟨50, by decide⟩, ⟨55, by decide⟩, ⟨49, by decide⟩, ⟨57, by decide⟩, ⟨48, by decide⟩, ⟨55, by decide⟩, ⟨52, by decide⟩, ⟨49, by decide⟩, ⟨54, by decide⟩, ⟨56, by decide⟩, ⟨52, by decide⟩, ⟨52, by decide⟩, ⟨52, by decide⟩, ⟨51, by decide⟩, ⟨54, by decide⟩, ⟨53, by decide⟩, ⟨53, by decide⟩, ⟨49, by decide⟩, ⟨48, by decide⟩, ⟨55, by decide⟩, ⟨48, by decide⟩, ⟨52, by decide⟩, ⟨51, by decide⟩, ⟨52, by decide⟩, ⟨50, by decide⟩, ⟨55, by decide⟩, ⟨49, by decide⟩, ⟨49, by decide⟩, ⟨53, by decide⟩, ⟨53, by decide⟩, ⟨57, by decide⟩, ⟨54, by decide⟩, ⟨57, by decide⟩, ⟨57, by decide⟩, ⟨53, by decide⟩, ⟨48, by decide⟩, ⟨56, by decide⟩, ⟨48, by decide⟩, ⟨57, by decide⟩, ⟨51, by decide⟩, ⟨48, by decide⟩, ⟨52, by decide⟩, ⟨50, by decide⟩, ⟨56, by decide⟩, ⟨56, by decide⟩, ⟨48, by decide⟩, ⟨49, by decide⟩, ⟨55, by decide⟩, ⟨55, by decide⟩, ⟨57, by decide⟩, ⟨48, by decide⟩, ⟨52, by decide⟩, ⟨49, by decide⟩, ⟨55, by decide⟩, ⟨52, by decide⟩, ⟨52, by decide⟩, ⟨57, by decide⟩, ⟨55, by decide⟩, ⟨55, by decide⟩, ⟨57, by decide⟩, ⟨50, by decide⟩]

private theorem digits_append {a b : Bytes} (ha : Digits a) (hb : Digits b) : Digits (a ++ b) :=
  fun x m => (List.mem_append.mp m).elim (ha x) (hb x)

private theorem limitC1_digits : Digits limitC1 := Digits.of_all (by decide +kernel)
private theorem limitC2_digits : Digits limitC2 := Digits.of_all (by decide +kernel)
private theorem limitC3_digits : Digits limitC3 := Digits.of_all (by decide +kernel)
private theorem limitC4_digits : Digits limitC4 := Digits.of_all (by decide +kernel)

private theorem limitC1_num : number limitC1 = 17976931348623158079372897140530341507993413271003782693617377898044496829276475 := by decide +kernel
private theorem limitC2_num : number limitC2 = 09466490179775872070963302864166928879109465555478519404026306574886715058206819 := by decide +kernel
private theorem limitC3_num : number limitC3 = 08902000708383676273854845817711531764475730270069855571366959622842914819860834 := by decide +kernel
private theorem limitC4_num : number limitC4 = 936475292719074168444365510704342711559699508093042880177904174497792 := by decide +kernel

private theorem limitC4_last : limitC4[68]? = some ⟨50, by decide⟩ := rfl

private theorem limit_text_of_eq {t : Slice Std.U8}
    (heq : t.val = ((limitC1 ++ limitC2) ++ limitC3) ++ limitC4) : LimitText t := by
  have h1 : limitC1.length = 80 := rfl
  have h2 : limitC2.length = 80 := rfl
  have h3 : limitC3.length = 80 := rfl
  have h4 : limitC4.length = 69 := rfl
  have ht : t.val.length = 309 := by simp [heq, h1, h2, h3, h4]
  have hd : Digits t.val := by
    rw [heq]
    exact digits_append (digits_append (digits_append limitC1_digits limitC2_digits) limitC3_digits) limitC4_digits
  have hval : number t.val = limit := by
    rw [heq, number_append, number_append, number_append, h2, h3, h4,
      limitC1_num, limitC2_num, limitC3_num, limitC4_num]
    decide +kernel
  have hlast : t.val[308]? = some ⟨50, by decide⟩ := by
    rw [heq, List.getElem?_append_right (by simp [h1, h2, h3])]
    simpa [h1, h2, h3] using limitC4_last
  refine ⟨hd, ht, hval, fun k h => ?_⟩
  refine number_pos (b := ⟨50, by decide⟩) (List.mem_of_getElem? (i := 308 - k) ?_) (by decide)
  rw [List.getElem?_drop, Nat.add_sub_cancel' (by omega)]
  exact hlast

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
/-- A number is refused exactly when it is too large for a double. -/
theorem overflows_exact (raw : Slice Std.U8) :
    ⦃⌜raw.val.length ≤ 8388608⌝⦄ request.json.json_number_overflows_double raw
    ⦃⇓ b => ⌜b = true ↔ Overflows raw.val⌝⦄ := by
  refine total_iff.mpr fun short => total (P := True) ?_ trivial
  unfold request.json.json_number_overflows_double
  generalize literal : Array.to_slice (Array.make (⟨309, by decide⟩ : Std.Usize) _ _) = t
  have text : LimitText t := limit_text_of_eq (by subst literal; rfl)
  clear literal
  have small : t.val.length < 2 ^ 40 := by rw [text.length]; decide
  refine @cut _ _ _ _ _ (fun b => b = true ↔ raw.val = []) (by unfold core.slice.Slice.is_empty; steps) fun b empty => ?_
  refine arms (fun yes => total_iff.mpr fun _ => ⟨_, rfl, ?_⟩) fun some => ?_
  · have none := empty.mp yes
    simpa [none] using Overflows.zero (raw := []) (show ∀ b ∈ ([] : Bytes), b.val = 48 by simp)
  have full : 0 < raw.val.length := List.length_pos_iff.mpr fun h => some (empty.mpr h)
  refine cut _ (parts_exact raw (by grind) full) fun p parts => ?_
  have no (h : ¬ Overflows raw.val) : (false = true ↔ Overflows raw.val) := by simp [h]
  refine arms (fun valid => ?_) fun bad => total_iff.mpr fun _ => ⟨_, rfl, by
    simpa using fun over : Overflows raw.val => bad (parts.valid.mpr over.1)⟩
  have written := parts.valid.mp valid
  have near := parts.near valid
  have low := parts.low
  have high := parts.high
  have partLe : (fraction raw.val).length ≤ raw.val.length := by rw [parts.part.length]; have := parts.part.room; omega
  have partIs := parts.part.length
  have pr := parts.part.room; have pl := parts.part.le
  have wr := parts.whole.room; have wl := parts.whole.le
  refine cut _ (zeros_exact raw p.int_start p.int_end parts.whole) fun a ⟨al, ar, zeros, rest, split, row, count, zero, head⟩ => ?_
  have compare := fun start stop i seen row => compare_exact raw start stop i t seen row
  refine arms (fun below => ?_) fun none => ?_
  · have below : a.val < p.int_end.val := below
    obtain ⟨b, tl, is⟩ : ∃ b tl, rest = b :: tl := by
      cases rest with
      | nil => have := row.length; simp at this; omega
      | cons b tl => exact ⟨b, tl, rfl⟩
    have s : Significant raw.val (rest ++ fraction raw.val) :=
      .of (b := b) (t := tl ++ fraction raw.val) (by rw [split, List.append_assoc]) zero (by rw [is]; rfl) (head b tl is)
    refine @cut _ _ _ _ _ (fun x : Std.Usize => x.val = p.int_end.val - a.val) (less _ _ ar rfl) fun x hx => ?_
    refine @cut _ _ _ _ _ (fun y : Std.I64 => y.val = x.val) (total_iff.mpr fun _ => ⟨_, rfl, signed_val _ (by omega)⟩) fun y hy => ?_
    refine @cut _ _ _ _ _ (fun z : Std.I64 => z.val = y.val - 1) (total_iff.mpr fun _ =>
      total (isub_spec _ _) (by rw [i64_half]; simp; omega)) fun z hz => ?_
    refine @cut _ _ _ _ _ (fun e : Std.I64 => e.val = z.val + p.exponent.val) (total_iff.mpr fun _ =>
      total (iadd_spec _ _) (by rw [i64_half]; omega)) fun e he => ?_
    have size := row.length
    obtain ⟨large, less', level⟩ := s.judge (e := p.exponent.val) (eff := e.val) written near short
      (by simp only [List.length_append]; omega) partLe (by simp only [List.length_append]; omega)
    refine arms (fun h => total_iff.mpr fun _ => ⟨_, rfl, by simpa using large h⟩) fun h1 =>
      arms (fun h => total_iff.mpr fun _ => ⟨_, rfl, no (less' h)⟩) fun h2 => ?_
    rw [level (by have : ¬ 308 < e.val := h1; have : ¬ e.val < 308 := h2; omega)]
    refine @cut _ _ _ _ _ (fun u => u = t) (total_iff.mpr fun _ => ⟨_, rfl, rfl⟩) fun u hu => ?_
    subst hu
    exact settle raw u (by omega) text row parts.part s.digits
  · have none : a.val = p.int_end.val := by have : ¬ a.val < p.int_end.val := none; omega
    have empty : rest = [] := List.length_eq_zero_iff.mp (by rw [row.length]; omega)
    subst empty
    refine cut _ (zeros_exact raw p.frac_start p.frac_end parts.part) fun f ⟨fl, fr, zeros', rest, split', row', count', zero', head⟩ => ?_
    have all : whole raw.val ++ fraction raw.val = (zeros ++ zeros') ++ rest := by rw [split, split']; simp
    have zero : ∀ b ∈ zeros ++ zeros', b.val = 48 := fun b m => (List.mem_append.mp m).elim (zero b) (zero' b)
    refine arms (fun same => total_iff.mpr fun _ => ⟨_, rfl, no (Overflows.zero ?_)⟩) fun differ => ?_
    · have : rest = [] := List.length_eq_zero_iff.mp (by
        have := congrArg UScalar.val same; rw [row'.length]; omega)
      rw [all, this, List.append_nil]; exact zero
    have differ : f.val ≠ p.frac_end.val := fun e => differ (UScalar.val_inj e)
    obtain ⟨b, tl, is⟩ : ∃ b tl, rest = b :: tl := by
      cases rest with
      | nil => have := row'.length; simp at this; omega
      | cons b tl => exact ⟨b, tl, rfl⟩
    have s : Significant raw.val rest := .of all zero is (head b tl is)
    refine @cut _ _ _ _ _ (fun x : Std.Usize => x.val = f.val - p.frac_start.val) (less _ _ fl rfl) fun x hx => ?_
    refine @cut _ _ _ _ _ (fun y : Std.I64 => y.val = x.val) (total_iff.mpr fun _ => ⟨_, rfl, signed_val _ (by omega)⟩) fun y hy => ?_
    refine @cut _ _ _ _ _ (fun z : Std.I64 => z.val = -y.val) (total_iff.mpr fun _ => by
      simpa using total (isub_spec ⟨0, by decide⟩ y) (by
        have h := i64_half; have z : (⟨0, by decide⟩ : Std.I64).val = 0 := rfl; omega)) fun z hz => ?_
    refine @cut _ _ _ _ _ (fun w : Std.I64 => w.val = z.val - 1) (total_iff.mpr fun _ =>
      total (isub_spec _ _) (by rw [i64_half]; simp; omega)) fun w hw => ?_
    refine @cut _ _ _ _ _ (fun e : Std.I64 => e.val = w.val + p.exponent.val) (total_iff.mpr fun _ =>
      total (iadd_spec _ _) (by rw [i64_half]; omega)) fun e he => ?_
    have size := row'.length
    obtain ⟨large, less', level⟩ := s.judge (e := p.exponent.val) (eff := e.val) written near short
      (by omega) partLe (by omega)
    refine arms (fun h => total_iff.mpr fun _ => ⟨_, rfl, by simpa using large h⟩) fun h1 =>
      arms (fun h => total_iff.mpr fun _ => ⟨_, rfl, no (less' h)⟩) fun h2 => ?_
    rw [level (by have : ¬ 308 < e.val := h1; have : ¬ e.val < 308 := h2; omega)]
    refine @cut _ _ _ _ _ (fun u => u = t) (total_iff.mpr fun _ => ⟨_, rfl, rfl⟩) fun u hu => ?_
    subst hu
    exact settle raw u (by omega) text (Row.empty wr) row' s.digits

end AuthzProof.JsonOverflow
