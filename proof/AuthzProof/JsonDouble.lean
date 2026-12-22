module
public import AuthzProof.JsonDigits
public import AuthzProof.ProtoJsonPresence

/-! Checking that a JSON number fits a double returns on every input. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do

set_option linter.deprecated.syntax false

namespace AuthzProof.JsonDouble
open Triple JsonDigits

/-! ## Doubles -/

@[spec] theorem scan_digit_run_spec (raw : Slice Std.U8) (start : Std.Usize) :
    ⦃⌜Short raw ∧ start.val ≤ raw.val.length⌝⦄ request.json.scan_digit_run_loop raw start
    ⦃⇓ r => ⌜start.val ≤ r.val ∧ r.val ≤ raw.val.length ∧
      ∀ (i : Nat) x, start.val ≤ i → i < r.val → raw.val[i]? = some x → 48 ≤ x.val ∧ x.val ≤ 57⌝⦄ := by
  refine total_iff.mpr fun ⟨short, le⟩ => total (P := True) ?_ trivial
  exact loop_total (body := fun i => request.json.scan_digit_run_loop.body raw i)
    (fun r => start.val ≤ r.val ∧ r.val ≤ raw.val.length ∧
      ∀ (i : Nat) x, start.val ≤ i → i < r.val → raw.val[i]? = some x → 48 ≤ x.val ∧ x.val ≤ 57)
    (fun i => raw.val.length - i.val) _
    (by
      rintro i ⟨_, _, _⟩
      unfold request.json.scan_digit_run_loop.body
      mvcgen <;> grind)
    start ⟨Nat.le_refl _, le, by omega⟩ (by simp only [LoopBound.steps]; grind)

@[spec] theorem scan_float_exponent_spec (raw : Slice Std.U8) (start : Std.Usize) :
    ⦃⌜Short raw ∧ start.val ≤ raw.val.length⌝⦄ request.json.scan_float_exponent raw start
    ⦃⇓ r => ⌜0 ≤ r.2.val ∧ r.2.val < 100000000⌝⦄ := by
  refine total_iff.mpr fun ⟨short, le⟩ => total (P := True) ?_ trivial
  exact loop_total (body := fun (s : Std.Usize × Bool × Std.I64) =>
      request.json.scan_float_exponent_loop.body raw s.1 s.2.1 s.2.2)
    (fun s => s.1.val ≤ raw.val.length ∧ 0 ≤ s.2.2.val ∧ s.2.2.val < 100000000)
    (fun s => raw.val.length - s.1.val) _
    (by
      rintro ⟨i, a, e⟩ ⟨_, _, _⟩
      dsimp only at *
      unfold request.json.scan_float_exponent_loop.body json.scalar.max_exponent
      mvcgen <;> grind [signed_val])
    (start, false, ⟨0, by decide⟩) ⟨le, by simp, by simp⟩ (by simp only [LoopBound.steps]; grind)

@[spec] theorem skip_zero_digits_spec (raw : Slice Std.U8) (start stop : Std.Usize) :
    ⦃⌜start.val ≤ stop.val ∧ stop.val ≤ raw.val.length⌝⦄ request.json.skip_zero_digits raw start stop
    ⦃⇓ r => ⌜start.val ≤ r.val ∧ r.val ≤ stop.val⌝⦄ := by
  refine total_iff.mpr fun ⟨le, room⟩ => total (P := True) ?_ trivial
  exact loop_total (body := fun i => request.json.skip_zero_digits_loop.body raw stop i)
    (fun r => start.val ≤ r.val ∧ r.val ≤ stop.val) (fun i => stop.val - i.val) _
    (by
      rintro i ⟨_, _⟩
      have := stop.bound
      unfold request.json.skip_zero_digits_loop.body
      mvcgen <;> grind)
    start ⟨Nat.le_refl _, le⟩ (by have := stop.bound; simp only [LoopBound.steps]; grind)

/-- The bytes between two places are digits. -/
def Run (raw : Slice Std.U8) (a b : Std.Usize) : Prop :=
  a.val ≤ b.val ∧ b.val ≤ raw.val.length ∧
    ∀ (i : Nat) x, a.val ≤ i → i < b.val → raw.val[i]? = some x → 48 ≤ x.val ∧ x.val ≤ 57

set_option maxHeartbeats 4000000 in
@[spec] theorem json_double_parts_spec (raw : Slice Std.U8) :
    ⦃⌜Short raw ∧ 0 < raw.val.length⌝⦄ request.json.json_double_parts raw
    ⦃⇓ p => ⌜Run raw p.int_start p.int_end ∧ Run raw p.frac_start p.frac_end ∧
      -100000000 < p.exponent.val ∧ p.exponent.val < 100000000⌝⦄ := by
  unfold request.json.json_double_parts Run
  mvcgen <;> grind

@[spec] theorem compare_over_threshold_spec (digit : Std.U8) (i : Std.Usize) (threshold : Slice Std.U8) :
    ⦃⌜Short threshold ∧ Digits threshold.val ∧ i.val ≤ threshold.val.length⌝⦄
    request.json.compare_over_threshold digit i threshold
    ⦃⇓ r => ⌜r.2.val ≤ threshold.val.length⌝⦄ := by
  refine total_iff.mpr fun ⟨short, all, _⟩ => total (P := True) ?_ trivial
  have digit : ∀ (i : Nat) x, threshold.val[i]? = some x → 48 ≤ x.val ∧ x.val ≤ 57 := fun _ _ => all.at
  unfold request.json.compare_over_threshold
  mvcgen <;> grind

@[spec] theorem compare_threshold_digits_spec (raw : Slice Std.U8) (start stop i : Std.Usize)
    (threshold : Slice Std.U8) :
    ⦃⌜(∃ a : Std.Usize, a.val ≤ start.val ∧ Run raw a stop) ∧ raw.val.length < 2 ^ 40 ∧
      threshold.val.length < 2 ^ 40 ∧ Digits threshold.val ∧ i.val ≤ threshold.val.length⌝⦄
    request.json.compare_threshold_digits raw start stop i threshold
    ⦃⇓ r => ⌜r.2.val ≤ threshold.val.length⌝⦄ := by
  refine total_iff.mpr fun ⟨⟨a, le, _, room, run⟩, small, short, all, first⟩ => total (P := True) ?_ trivial
  exact loop_total (body := fun (s : Std.Usize × Std.Usize) =>
      request.json.compare_threshold_digits_loop.body raw stop threshold s.1 s.2)
    (fun s => start.val ≤ s.2.val ∧ s.1.val ≤ threshold.val.length) (fun s => stop.val - s.2.val) _
    (by
      rintro ⟨i, p⟩ inv
      have := stop.bound
      dsimp only at *
      unfold request.json.compare_threshold_digits_loop.body
      mvcgen <;> grind)
    (i, start) ⟨Nat.le_refl _, first⟩ (by simp only [LoopBound.steps]; grind)

/-- Zero depends only on the significant digits before the exponent marker.
    The same predicate applies to the bytes of a quoted number. -/
def ZeroMantissa (raw : List Std.U8) : Prop :=
  ∀ b ∈ raw.takeWhile (fun b => b.val != 101 && b.val != 69), ¬ (49 ≤ b.val ∧ b.val ≤ 57)

private theorem zeroMantissa_cons (b : Std.U8) (tail : List Std.U8) :
    ZeroMantissa (b :: tail) ↔
      b.val = 101 ∨ b.val = 69 ∨ (¬ (49 ≤ b.val ∧ b.val ≤ 57) ∧ ZeroMantissa tail) := by
  by_cases e : b.val = 101
  · simp [ZeroMantissa, e]
  by_cases E : b.val = 69
  · simp [ZeroMantissa, E]
  simp [ZeroMantissa, e, E, or_imp, forall_and]

@[spec] theorem decimal_is_zero_spec (raw : Slice Std.U8) :
    ⦃⌜True⌝⦄ request.json.decimal_is_zero raw ⦃⇓ b => ⌜b = true ↔ ZeroMantissa raw.val⌝⦄ := by
  have walk : ∀ iter : core.slice.iter.Iter Std.U8, iter.remaining = raw.val →
      ⦃⌜True⌝⦄ request.json.decimal_is_zero_loop iter
      ⦃⇓ b => ⌜b = true ↔ ZeroMantissa raw.val⌝⦄ := fun iter same =>
    loop_total (fun (s : core.slice.iter.Iter Std.U8) => ZeroMantissa s.remaining ↔ ZeroMantissa raw.val)
      (fun s => s.remaining.length) (fun b => b = true ↔ ZeroMantissa raw.val)
      (by
        rintro ⟨remaining⟩ inv
        unfold request.json.decimal_is_zero_loop.body
        cases remaining with
        | nil =>
          simp only [core.slice.iter.IteratorSliceIter.next_nil, bind_ok]
          exact total_iff.mpr fun _ => ⟨.done true, rfl, by simpa [ZeroMantissa] using inv.symm⟩
        | cons b tail =>
          dsimp only at inv
          rw [zeroMantissa_cons] at inv
          simp only [core.slice.iter.IteratorSliceIter.next_cons, bind_ok]
          mvcgen <;> simp only [Primitives.uscalar_eq_iff] at * <;> grind)
      iter (by rw [same]) (by simp [LoopBound.steps])
  unfold request.json.decimal_is_zero
  mvcgen [walk] <;> grind

/-- A negative zero retains presence. The sign is independent of the zero
    mantissa test, including when the spelling has a fraction or exponent. -/
def DefaultFloat (raw : List Std.U8) : Prop :=
  ZeroMantissa raw ∧ ∀ b, raw[0]? = some b → b.val ≠ 45

@[spec] theorem is_default_float_spec (raw : Slice Std.U8) :
    ⦃⌜True⌝⦄ request.json.is_default_float raw ⦃⇓ b => ⌜b = true ↔ DefaultFloat raw.val⌝⦄ := by
  have empty : DefaultFloat [] := by simp [DefaultFloat, ZeroMantissa]
  unfold request.json.is_default_float
  mvcgen -trivial
  all_goals try grind [DefaultFloat]
  rename_i read
  have zero : ZeroMantissa raw.val := by grind
  simp [DefaultFloat, zero, read, Primitives.uscalar_eq_iff]
  grind

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
@[spec] theorem json_number_overflows_double_spec (raw : Slice Std.U8) :
    ⦃⌜raw.val.length < 2 ^ 40⌝⦄ request.json.json_number_overflows_double raw ⦃⇓ _ => ⌜True⌝⦄ := by
  refine total_iff.mpr fun short => total (P := True) ?_ trivial
  unfold request.json.json_number_overflows_double
  generalize literal : Array.to_slice (Array.make (⟨309, by decide⟩ : Std.Usize) _ _) = limit
  have small : limit.val.length < 2 ^ 40 := by
    subst literal; exact Nat.lt_of_le_of_lt (Nat.le_of_eq (Array.len _)) (by decide)
  have digits : Digits limit.val := by subst literal; exact Digits.of_all (by decide +kernel)
  clear literal
  refine cut (fun b => b = false → 0 < raw.val.length) (by steps) fun b full => ?_
  refine arms (fun _ => by mvcgen) fun some => ?_
  have full := full (by simpa using some)
  refine cut (fun p => Run raw p.int_start p.int_end ∧ Run raw p.frac_start p.frac_end ∧
      -100000000 < p.exponent.val ∧ p.exponent.val < 100000000)
    (by steps) fun p ⟨whole, part, lo, hi⟩ => ?_
  refine arms (fun _ => ?_) fun _ => by mvcgen
  have runs := whole; have runs' := part
  unfold Run at runs runs'
  refine cut (fun r => p.int_start.val ≤ r.val ∧ r.val ≤ p.int_end.val)
    (by steps) fun a ha => ?_
  have compare : ∀ (start stop i : Std.Usize) (t : Slice Std.U8), (∃ a : Std.Usize, a.val ≤ start.val ∧ Run raw a stop) →
      t.val.length < 2 ^ 40 → Digits t.val → i.val ≤ t.val.length → ⦃⌜True⌝⦄
      request.json.compare_threshold_digits raw start stop i t ⦃⇓ r => ⌜r.2.val ≤ t.val.length⌝⦄ :=
    fun start stop i t a b c d => total_iff.mpr fun _ =>
      total (compare_threshold_digits_spec raw start stop i t) ⟨a, short, b, c, d⟩
  refine arms (fun below => ?_) fun _ => ?_
  · refine @cut _ _ _ _ _ (fun x : Std.Usize => x.val = p.int_end.val - a.val) (by steps) fun x hx => ?_
    refine @cut _ _ _ _ _ (fun y : Std.I64 => y.val = x.val)
      (total_iff.mpr fun _ => ⟨_, rfl, signed_val _ (by grind)⟩) fun y hy => ?_
    refine @cut _ _ _ _ _ (fun z : Std.I64 => z.val = y.val - 1) (by steps) fun z hz => ?_
    refine @cut _ _ _ _ _ (fun _ : Std.I64 => True) (by steps) fun e _ => ?_
    refine arms (fun _ => by mvcgen) fun _ => arms (fun _ => by mvcgen) fun _ => ?_
    refine @cut _ _ _ _ _ (fun t => t = limit) (total_iff.mpr fun _ => ⟨_, rfl, rfl⟩) fun t ht => ?_
    subst ht
    refine @cut _ _ _ _ _ (fun r : Std.U8 × Std.Usize => r.2.val ≤ t.val.length)
      (compare _ _ _ _ ⟨p.int_start, ha.1, whole⟩ small digits (Nat.zero_le _)) fun ⟨c, i⟩ hi => ?_
    refine arms (fun _ => by mvcgen) fun _ => ?_
    refine @cut _ _ _ _ _ (fun _ : Std.U8 × Std.Usize => True)
      (total_iff.mpr fun _ => ?_) fun ⟨c, i⟩ _ => ?_
    · obtain ⟨r, e, _⟩ := total (compare _ _ i _ ⟨p.frac_start, Nat.le_refl _, part⟩ small digits hi) trivial
      exact ⟨r, e, trivial⟩
    exact arms (fun _ => by mvcgen) fun _ => by mvcgen
  · refine @cut _ _ _ _ _ (fun f : Std.Usize => p.frac_start.val ≤ f.val ∧ f.val ≤ p.frac_end.val) (by steps) fun f hf => ?_
    refine arms (fun _ => by mvcgen) fun _ => ?_
    refine @cut _ _ _ _ _ (fun x : Std.Usize => x.val = f.val - p.frac_start.val) (by steps) fun x hx => ?_
    refine @cut _ _ _ _ _ (fun y : Std.I64 => y.val = x.val)
      (total_iff.mpr fun _ => ⟨_, rfl, signed_val _ (by grind)⟩) fun y hy => ?_
    refine @cut _ _ _ _ _ (fun z : Std.I64 => z.val = 0 - y.val) (by steps) fun z hz => ?_
    refine @cut _ _ _ _ _ (fun w : Std.I64 => w.val = z.val - 1) (by steps) fun w hw => ?_
    refine @cut _ _ _ _ _ (fun _ : Std.I64 => True) (by steps) fun e _ => ?_
    refine arms (fun _ => by mvcgen) fun _ => arms (fun _ => by mvcgen) fun _ => ?_
    refine @cut _ _ _ _ _ (fun t => t = limit) (total_iff.mpr fun _ => ⟨_, rfl, rfl⟩) fun t ht => ?_
    subst ht
    refine @cut _ _ _ _ _ (fun r : Std.U8 × Std.Usize => r.2.val ≤ t.val.length)
      (compare _ _ _ _ ⟨p.int_start, runs.1, whole⟩ small digits (Nat.zero_le _)) fun ⟨c, i⟩ hi => ?_
    refine arms (fun _ => by mvcgen) fun _ => ?_
    refine @cut _ _ _ _ _ (fun _ : Std.U8 × Std.Usize => True)
      (total_iff.mpr fun _ => ?_) fun ⟨c, i⟩ _ => ?_
    · obtain ⟨r, e, _⟩ := total (compare _ _ i _ ⟨p.frac_start, hf.1, part⟩ small digits hi) trivial
      exact ⟨r, e, trivial⟩
    exact arms (fun _ => by mvcgen) fun _ => by mvcgen

@[spec] theorem validate_float_spec (v : json.Value) :
    ⦃⌜match v with
      | .Number r => r.val.length < 2 ^ 40
      | .String r => r.bytes.val.length < 2 ^ 40
      | _ => True⌝⦄ request.json.validate_float v ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold request.json.validate_float
  cases v <;> steps

end AuthzProof.JsonDouble
