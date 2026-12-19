module
public import AuthzProof.JsonDigits

/-! Timestamps, durations and field masks written in JSON are read without panic or overflow. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do

set_option linter.deprecated.syntax false

namespace AuthzProof.JsonTime
open Triple JsonText JsonDigits

/-! ## Dates and durations -/

@[spec] theorem mask_eq_spec (a b) : ⦃⌜True⌝⦄ request.json.MaskState.Insts.CoreCmpPartialEqMaskState.eq a b
    ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold request.json.MaskState.Insts.CoreCmpPartialEqMaskState.eq; mvcgen

@[spec] theorem parse_digits_spec (bytes : Slice Std.U8) :
    ⦃⌜True⌝⦄ request.json.parse_u64_digits bytes
    ⦃⇓ r => ⌜∀ v, r = some v → v.val < 10 ^ bytes.val.length⌝⦄ := by
  have walk : ∀ iter acc, iter.remaining = bytes.val → acc.val = 0 →
      ⦃⌜True⌝⦄ request.json.parse_u64_digits_loop iter acc
      ⦃⇓ r => ⌜∀ v, r = some v → v.val < 10 ^ bytes.val.length⌝⦄ := fun iter acc hi ha => loop_total
    (body := fun (s : core.slice.iter.Iter Std.U8 × Std.U64) => request.json.parse_u64_digits_loop.body s.1 s.2)
    (fun s => s.1.remaining.length ≤ bytes.val.length ∧
      s.2.val < 10 ^ (bytes.val.length - s.1.remaining.length))
    (fun s => s.1.remaining.length) _
    (by
      rintro ⟨⟨remaining⟩, acc⟩ ⟨le, lt⟩
      dsimp only at le lt ⊢
      unfold request.json.parse_u64_digits_loop.body
      cases remaining with
      | nil => mvcgen <;> grind
      | cons x xs =>
        simp only [List.length_cons] at le lt ⊢
        have next : acc.val * 10 + 9 < 10 ^ (bytes.val.length - xs.length) := by
          have : bytes.val.length - xs.length = bytes.val.length - (xs.length + 1) + 1 := by omega
          rw [this, Nat.pow_succ]; omega
        clear lt
        mvcgen <;> grind)
    (iter, acc) (by simp [hi, ha]) (by simp [LoopBound.steps])
  unfold request.json.parse_u64_digits
  mvcgen [walk]
  all_goals grind

@[spec] theorem parse_digits_i64_spec (bytes : Slice Std.U8) :
    ⦃⌜True⌝⦄ request.json.parse_digits_i64 bytes
    ⦃⇓ r => ⌜∀ v, r = some v → 0 ≤ v.val ∧ v.val < 10 ^ bytes.val.length⌝⦄ := by
  have up : ((10 ^ bytes.val.length : Nat) : Int) = (10 : Int) ^ bytes.val.length := by simp
  unfold request.json.parse_digits_i64
  mvcgen <;> grind [signed_val]

@[spec] theorem parse_nanos_spec (bytes : Slice Std.U8) :
    ⦃⌜True⌝⦄ request.json.parse_nanos bytes
    ⦃⇓ r => ⌜∀ v, r = some v → 0 ≤ v.val ∧ v.val < 10 ^ 9⌝⦄ := by
  have walk : ∀ v k, 0 ≤ v.val → k.val ≤ 9 → v.val < 10 ^ k.val →
      ⦃⌜True⌝⦄ request.json.parse_nanos_loop v k ⦃⇓ r => ⌜0 ≤ r.val ∧ r.val < 10 ^ 9⌝⦄ :=
    fun v k a b c => loop_total
    (body := fun (s : Std.I64 × Std.Usize) => request.json.parse_nanos_loop.body s.1 s.2)
    (fun s => 0 ≤ s.1.val ∧ s.2.val ≤ 9 ∧ s.1.val < 10 ^ s.2.val) (fun s => 9 - s.2.val) _
    (by
      rintro ⟨v, k⟩ ⟨a, b, c⟩
      dsimp only at *
      have small : ∀ n : Nat, n ≤ 9 → (10 : Int) ^ n ≤ 10 ^ 9 := fun n h => by
        have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
        rcases this with h|h|h|h|h|h|h|h|h|h <;> subst h <;> decide
      have le := small _ b
      unfold request.json.parse_nanos_loop.body
      mvcgen <;> grind)
    (v, k) ⟨a, b, c⟩ (by simp only [LoopBound.steps]; grind)
  unfold request.json.parse_nanos
  mvcgen [walk] <;> grind

@[spec] theorem parse_slice_i64_spec (raw : Slice Std.U8) (start len : Std.Usize) :
    ⦃⌜start.val + len.val ≤ raw.val.length⌝⦄ request.json.parse_slice_i64 raw start len
    ⦃⇓ r => ⌜∀ v, r = .Ok v → 0 ≤ v.val ∧ v.val < 10 ^ len.val⌝⦄ := by
  unfold request.json.parse_slice_i64
  mvcgen <;> grind

@[spec] theorem parse_fraction_spec (raw : Slice Std.U8) (start : Std.Usize) :
    ⦃⌜Short raw ∧ start.val ≤ raw.val.length⌝⦄ request.json.parse_fraction raw start
    ⦃⇓ r => ⌜∀ p, r = .Ok p → p.1.val ≤ raw.val.length⌝⦄ := by
  refine total_iff.mpr fun ⟨short, le⟩ => total (P := True) ?_ trivial
  have walk : ⦃⌜True⌝⦄ request.json.parse_fraction_loop raw start
      ⦃⇓ r => ⌜start.val ≤ r.val ∧ r.val ≤ raw.val.length⌝⦄ := loop_total
    (fun i => start.val ≤ i.val ∧ i.val ≤ raw.val.length) (fun i => raw.val.length - i.val) _
    (by
      intro i inv
      unfold request.json.parse_fraction_loop.body
      mvcgen <;> grind)
    start ⟨Nat.le_refl _, le⟩ (by simp only [LoopBound.steps]; grind)
  unfold request.json.parse_fraction
  mvcgen [walk] <;> grind

@[spec] theorem parse_zone_spec (zone : Slice Std.U8) :
    ⦃⌜True⌝⦄ request.json.parse_zone zone
    ⦃⇓ r => ⌜∀ v, r = .Ok v → -100000 < v.val ∧ v.val < 100000⌝⦄ := by
  have len : zone.len.val = zone.val.length := by simp
  unfold request.json.parse_zone
  mvcgen <;> grind

@[spec] theorem sum_month_days_spec (month feb : Std.I64) :
    ⦃⌜0 ≤ month.val ∧ month.val ≤ 12 ∧ 0 ≤ feb.val ∧ feb.val ≤ 31⌝⦄ request.json.sum_month_days month feb
    ⦃⇓ r => ⌜0 ≤ r.val ∧ r.val ≤ 400⌝⦄ := by
  refine total_iff.mpr fun ⟨a, b, c, d⟩ => total (P := True) ?_ trivial
  have small : (IScalar.hcast .Usize month).val = month.val := by
    simp only [IScalar.hcast, UScalar.wrap, usize_size]; omega
  have walk : ∀ limit : Std.Usize, limit.val = month.val → ⦃⌜True⌝⦄
      request.json.sum_month_days_loop feb ⟨0, by decide⟩ ⟨1, by decide⟩ limit
      ⦃⇓ r => ⌜0 ≤ r.val ∧ r.val ≤ 400⌝⦄ := fun limit e => loop_total
    (body := fun (s : Std.I64 × Std.Usize) => request.json.sum_month_days_loop.body feb limit s.1 s.2)
    (fun s => 0 ≤ s.1.val ∧ s.1.val ≤ 31 * s.2.val ∧ s.2.val ≤ 12) (fun s => 12 - s.2.val) _
    (by
      rintro ⟨v, k⟩ ⟨_, _, _⟩
      dsimp only at *
      unfold request.json.sum_month_days_loop.body
      mvcgen <;> grind)
    (⟨0, by decide⟩, ⟨1, by decide⟩) (by simp) (by simp only [LoopBound.steps]; grind)
  unfold request.json.sum_month_days
  mvcgen [walk] <;> grind

@[spec] theorem days_before_year_spec (year : Std.I64) :
    ⦃⌜1 ≤ year.val ∧ year.val < 100000⌝⦄ request.json.days_before_year year
    ⦃⇓ r => ⌜-100000000 < r.val ∧ r.val < 100000000⌝⦄ := by
  unfold request.json.days_before_year
  mvcgen <;> grind

set_option maxHeartbeats 8000000 in
@[spec] theorem parse_timestamp_spec (raw : Slice Std.U8) :
    ⦃⌜raw.val.length < 2 ^ 40⌝⦄ request.json.parse_timestamp raw ⦃⇓ _ => ⌜True⌝⦄ := by
  refine total_iff.mpr fun short => total (P := True) ?_ trivial
  have len : raw.len.val = raw.val.length := by simp
  have step : ∀ (start len : Std.Usize), start.val + len.val ≤ raw.val.length → len.val ≤ 4 →
      ⦃⌜True⌝⦄ request.json.parse_slice_i64 raw start len
      ⦃⇓ r => ⌜∀ v, r = .Ok v → 0 ≤ v.val ∧ v.val < 10000⌝⦄ := fun start len a b => by
    refine total_iff.mpr fun _ => ?_
    obtain ⟨r, e, q⟩ := total (parse_slice_i64_spec raw start len) a
    refine ⟨r, e, fun v hv => ⟨(q v hv).1, Int.lt_of_lt_of_le (q v hv).2 ?_⟩⟩
    have : len.val = 0 ∨ len.val = 1 ∨ len.val = 2 ∨ len.val = 3 ∨ len.val = 4 := by omega
    rcases this with h|h|h|h|h <;> rw [h] <;> decide
  unfold request.json.parse_timestamp
  refine arms (fun _ => by mvcgen) fun long => ?_
  have long : 20 ≤ raw.val.length := by grind
  iterate 5
    refine cut (fun _ => True) (by mvcgen <;> grind) fun _ _ => ?_
    refine arms (fun _ => by mvcgen) fun _ => ?_
  have part : ∀ {β : Type} {R : β → Prop} (start len : Std.Usize) (f : _ → Aeneas.Bounded.Result β),
      start.val + len.val ≤ raw.val.length → len.val ≤ 4 →
      (∀ e, ⦃⌜True⌝⦄ f (.Break (.Err e)) ⦃⇓ r => ⌜R r⌝⦄) →
      (∀ v : Std.I64, 0 ≤ v.val ∧ v.val < 10000 → ⦃⌜True⌝⦄ f (.Continue v) ⦃⇓ r => ⌜R r⌝⦄) →
      ⦃⌜True⌝⦄ (request.json.parse_slice_i64 raw start len >>= fun r =>
        core.result.Result.Insts.CoreOpsTry.branch r >>= f) ⦃⇓ r => ⌜R r⌝⦄ := fun start len f a b no yes => by
    refine cut _ (step start len a b) fun r hr => ?_
    cases r with
    | Err e => exact cut (fun c => c = .Break (.Err e)) (by mvcgen) fun c h => h ▸ no e
    | Ok v => exact cut (fun c => c = .Continue v) (by mvcgen) fun c h => h ▸ yes v (hr v rfl)
  refine part _ _ _ (by simpa using by omega) (by simp) (fun e => by mvcgen) fun year hy => ?_
  refine part _ _ _ (by simpa using by omega) (by simp) (fun e => by mvcgen) fun month hm => ?_
  refine part _ _ _ (by simpa using by omega) (by simp) (fun e => by mvcgen) fun day hd => ?_
  refine part _ _ _ (by simpa using by omega) (by simp) (fun e => by mvcgen) fun hour hh => ?_
  refine part _ _ _ (by simpa using by omega) (by simp) (fun e => by mvcgen) fun minute hn => ?_
  refine part _ _ _ (by simpa using by omega) (by simp) (fun e => by mvcgen) fun second hs => ?_
  clear part step
  refine cut (fun _ : Std.I64 => True) (by steps) fun _ _ => ?_
  join leap anyLeap : fun _ : Bool => True
  · mvcgen -trivial [anyLeap]; all_goals grind
  intro leap _
  tidy
  join feb anyFeb : fun f : Std.I64 => 28 ≤ f.val ∧ f.val ≤ 29
  · mvcgen -trivial [anyFeb]; all_goals grind
  intro feb hf
  tidy
  have year1 : ∀ h, ¬year = ⟨0, h⟩ → 1 ≤ year.val := fun h ne => by
    have : year.val ≠ 0 := fun e => ne (by cases year; cases e; rfl)
    omega
  steps

@[spec] theorem find_dot_spec (bytes : Slice Std.U8) :
    ⦃⌜Short bytes⌝⦄ request.json.find_dot bytes ⦃⇓ r => ⌜r.val ≤ bytes.val.length⌝⦄ := by
  refine total_iff.mpr fun short => total (P := True) ?_ trivial
  exact loop_total (body := fun i => request.json.find_dot_loop.body bytes i)
    (fun i => i.val ≤ bytes.val.length) (fun i => bytes.val.length - i.val) _
    (by
      intro i inv
      unfold request.json.find_dot_loop.body
      mvcgen <;> grind)
    ⟨0, by decide⟩ (Nat.zero_le _) (by simp only [LoopBound.steps]; grind)

@[spec] theorem parse_duration_frac_spec (tail : Slice Std.U8) :
    ⦃⌜True⌝⦄ request.json.parse_duration_frac tail
    ⦃⇓ r => ⌜∀ v, r = .Ok v → 0 ≤ v.val ∧ v.val < 10 ^ 9⌝⦄ := by
  unfold request.json.parse_duration_frac
  mvcgen <;> grind

set_option maxHeartbeats 4000000 in
@[spec] theorem parse_duration_spec (raw : Slice Std.U8) :
    ⦃⌜raw.val.length < 2 ^ 40⌝⦄ request.json.parse_duration raw ⦃⇓ _ => ⌜True⌝⦄ := by
  refine total_iff.mpr fun short => total (P := True) ?_ trivial
  have len : raw.len.val = raw.val.length := by simp
  unfold request.json.parse_duration
  mvcgen <;> grind

/-! ## Field masks -/

@[spec] theorem step_mask_spec (state b) (out : alloc.vec.Vec Std.U8) :
    ⦃⌜out.val.length < 2 ^ 41⌝⦄ request.json.step_mask state b out
    ⦃⇓ r => ⌜r.2.val.length ≤ out.val.length + 2⌝⦄ := by
  unfold request.json.step_mask
  cases state <;> mvcgen <;> grind

@[spec] theorem normalize_mask_segment_spec (seg : Slice Std.U8) :
    ⦃⌜seg.val.length < 2 ^ 40⌝⦄ request.json.normalize_mask_segment seg
    ⦃⇓ r => ⌜∀ v, r = .Ok v → v.val.length ≤ 2 * seg.val.length⌝⦄ := by
  refine total_iff.mpr fun short => total (P := True) ?_ trivial
  have walk : ∀ iter, iter.remaining = seg.val →
      ⦃⌜True⌝⦄ request.json.normalize_mask_segment_loop iter (alloc.vec.Vec.new _) .Start
      ⦃⇓ r => ⌜∀ v, r = .Ok v → v.val.length ≤ 2 * seg.val.length⌝⦄ := fun iter hi => loop_total
    (body := fun (s : core.slice.iter.Iter Std.U8 × alloc.vec.Vec Std.U8 × request.json.MaskState) =>
      request.json.normalize_mask_segment_loop.body s.1 s.2.1 s.2.2)
    (fun s => s.2.1.val.length + 2 * s.1.remaining.length ≤ 2 * seg.val.length)
    (fun s => s.1.remaining.length) _
    (by
      rintro ⟨⟨remaining⟩, out, state⟩ inv
      dsimp only at inv ⊢
      unfold request.json.normalize_mask_segment_loop.body
      cases remaining <;> simp only [List.length_cons, List.length_nil] at inv ⊢ <;> mvcgen <;> grind)
    (iter, alloc.vec.Vec.new _, .Start) (by simp [hi]) (by simp [LoopBound.steps])
  unfold request.json.normalize_mask_segment
  mvcgen [walk] <;> grind

/-- The paths of a mask and the bytes in them are bounded by the mask's text. -/
@[spec] theorem parse_field_mask_spec (raw : Slice Std.U8) :
    ⦃⌜raw.val.length < 2 ^ 40⌝⦄ request.json.parse_field_mask raw
    ⦃⇓ r => ⌜∀ v, r = .Ok v → v.val.length ≤ raw.val.length + 1 ∧
      ∀ p ∈ v.val, p.val.length ≤ 2 * raw.val.length⌝⦄ := by
  refine total_iff.mpr fun short => total (P := True) ?_ trivial
  have len : raw.len.val = raw.val.length := by simp
  have walk : ⦃⌜True⌝⦄ request.json.parse_field_mask_loop raw (alloc.vec.Vec.new _) ⟨0, by decide⟩ false ⟨0, by decide⟩
      ⦃⇓ r => ⌜∀ v, r = .Ok v → v.val.length ≤ raw.val.length + 1 ∧
        ∀ p ∈ v.val, p.val.length ≤ 2 * raw.val.length⌝⦄ := loop_total
    (body := fun (s : alloc.vec.Vec (alloc.vec.Vec Std.U8) × Std.Usize × Bool × Std.Usize) =>
      request.json.parse_field_mask_loop.body raw s.1 s.2.1 s.2.2.1 s.2.2.2)
    (fun s => s.1.val.length ≤ s.2.2.2.val ∧ s.2.1.val ≤ s.2.2.2.val ∧ s.2.2.2.val ≤ raw.val.length + 1 ∧
      ∀ p ∈ s.1.val, p.val.length ≤ 2 * raw.val.length)
    (fun s => raw.val.length + 1 - s.2.2.2.val) _
    (by
      rintro ⟨paths, start, quoted, i⟩ ⟨_, _, _, all⟩
      dsimp only at *
      unfold request.json.parse_field_mask_loop.body json.max_array_items
      mvcgen <;> grind)
    _ (by simp) (by simp only [LoopBound.steps]; grind)
  unfold request.json.parse_field_mask
  mvcgen [walk] <;> grind

end AuthzProof.JsonTime
