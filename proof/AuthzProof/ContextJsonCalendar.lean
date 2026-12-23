module
public import AuthzProof.JsonClock

/-! The date the encoder writes for a day is the date a reader counts back to
    the same day: years are taken from 1 March in cycles of 400. -/

@[expose] public section
open Aeneas.Bounded authz
set_option linter.deprecated.syntax false
set_option autoImplicit false

namespace AuthzProof.ContextJson
open JsonClock

/-- Days counted without the leap days, so that a year is always 365. -/
def evened (n : Nat) : Nat := n - n / 1460 + n / 36524 - n / 146096
/-- The first day of a year of the cycle. -/
def opens (y : Nat) : Nat := 365 * y + y / 4 - y / 100

theorem evened_mono {a b : Nat} (h : a ≤ b) : evened a ≤ evened b := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step b _ ih => refine Nat.le_trans ih ?_; unfold evened; omega

set_option maxRecDepth 20000 in
/-- The first and the last day of each year fall in it. -/
theorem evened_ends : ∀ y < 400, 365 * y ≤ evened (opens y) ∧ (y = 0 ∨ evened (opens y - 1) < 365 * y) := by decide

/-- The year of the cycle and the day of that year. -/
theorem cycle_year {doe yoe : Nat} (high : doe < 146097) (y : yoe = evened doe / 365) :
    yoe ≤ 399 ∧ opens yoe ≤ doe ∧ doe < opens yoe + 366 ∧
      (doe = opens yoe + 365 → (yoe + 1) % 4 = 0 ∧ ((yoe + 1) % 100 ≠ 0 ∨ yoe = 399)) := by
  have top : yoe ≤ 399 := by unfold evened at y; omega
  have start := evened_ends yoe (by omega)
  have starts : opens yoe ≤ doe := by
    refine Nat.le_of_not_lt fun early => ?_
    have : 0 < yoe := Nat.pos_of_ne_zero fun e => by rw [e] at early; simp [opens] at early
    have := evened_mono (show doe ≤ opens yoe - 1 by omega)
    omega
  refine ⟨top, starts, ?_⟩
  rcases Nat.lt_or_ge yoe 399 with small | last
  · have next := evened_ends (yoe + 1) (by omega)
    have ends : doe < opens (yoe + 1) := by
      refine Nat.lt_of_not_le fun late => ?_
      have := evened_mono late
      omega
    have grows : opens (yoe + 1) = opens yoe + 365 ∨
        opens (yoe + 1) = opens yoe + 366 ∧ (yoe + 1) % 4 = 0 ∧ (yoe + 1) % 100 ≠ 0 := by
      unfold opens
      rcases Nat.lt_or_ge (yoe % 4) 3 with a | a
      · left
        have : (yoe + 1) / 4 = yoe / 4 := by omega
        have : (yoe + 1) / 100 = yoe / 100 := by omega
        omega
      · have : (yoe + 1) / 4 = yoe / 4 + 1 := by omega
        rcases Nat.eq_zero_or_pos ((yoe + 1) % 100) with b | b
        · have : (yoe + 1) / 100 = yoe / 100 + 1 := by omega
          left; omega
        · have : (yoe + 1) / 100 = yoe / 100 := by omega
          right; omega
    rcases grows with g | ⟨g, a, b⟩
    · exact ⟨by omega, fun h => by omega⟩
    · exact ⟨by omega, fun _ => ⟨a, .inl b⟩⟩
  · have : yoe = 399 := by omega
    subst this
    change doe < 146097 at high
    refine ⟨by unfold opens; omega, fun _ => by decide⟩

set_option maxRecDepth 20000 in
/-- The month, counted from March, and the day of the month. -/
theorem year_month : ∀ doy < 366, (5 * doy + 2) / 153 ≤ 11 ∧ (153 * ((5 * doy + 2) / 153) + 2) / 5 ≤ doy := by decide

/-- The days before a March year, whatever cycle it is in. -/
theorem before_cycle (era yoe : Nat) (top : yoe ≤ 399) : beforeYear (yoe + era * 400 + 1) = 146097 * era + opens yoe := by
  have closed := beforeYear_closed (yoe + era * 400)
  have a : (yoe + era * 400) / 4 = yoe / 4 + era * 100 := by omega
  have b : (yoe + era * 400) / 100 = yoe / 100 + era * 4 := by omega
  have c : (yoe + era * 400) / 400 = era := by omega
  unfold opens; omega

theorem months_before (y : Nat) : beforeMonth y 1 = 0 ∧ beforeMonth y 2 = 31 ∧ beforeMonth y 3 = 31 + monthDays y 2 ∧ beforeMonth y 4 = 62 + monthDays y 2 ∧
    beforeMonth y 5 = 92 + monthDays y 2 ∧ beforeMonth y 6 = 123 + monthDays y 2 ∧ beforeMonth y 7 = 153 + monthDays y 2 ∧
    beforeMonth y 8 = 184 + monthDays y 2 ∧ beforeMonth y 9 = 215 + monthDays y 2 ∧ beforeMonth y 10 = 245 + monthDays y 2 ∧
    beforeMonth y 11 = 276 + monthDays y 2 ∧ beforeMonth y 12 = 306 + monthDays y 2 := by
  simp only [beforeMonth, monthDays]; simp; omega

theorem month_lengths (y : Nat) : (monthDays y 2 = 28 ∨ monthDays y 2 = 29) ∧ (Leap y → monthDays y 2 = 29) ∧
    (∀ m, m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 → monthDays y m = 30) ∧
    (∀ m, m = 1 ∨ m = 3 ∨ m = 5 ∨ m = 7 ∨ m = 8 ∨ m = 10 ∨ m = 12 → monthDays y m = 31) := by
  refine ⟨?_, fun h => ?_, fun m h => ?_, fun m h => ?_⟩
  · rw [monthDays, ite_eq_left rfl]; split <;> omega
  · rw [monthDays, ite_eq_left rfl, ite_eq_left h]
  · rw [monthDays, ite_eq_right (by omega), ite_eq_left h]
  · rw [monthDays, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- A day, counted from 1 March of year 0, and the date written for it. -/
theorem date_counts {z era yoe doy mp y m d : Nat} (after : 306 ≤ z)
    (he : era = z / 146097) (hyoe : yoe = evened (z % 146097) / 365) (hdoy : doy = z % 146097 - opens yoe) (hmp : mp = (5 * doy + 2) / 153)
    (hm : m = if mp < 10 then mp + 3 else mp - 9) (hd : d = doy - (153 * mp + 2) / 5 + 1)
    (hy : y = yoe + era * 400 + if m ≤ 2 then 1 else 0) :
    1 ≤ y ∧ 1 ≤ m ∧ m ≤ 12 ∧ 1 ≤ d ∧ d ≤ monthDays y m ∧ beforeYear y + beforeMonth y m + d + 305 = z := by
  obtain ⟨top, starts, ends, leap⟩ := cycle_year (Nat.mod_lt z (show 0 < 146097 by decide)) hyoe
  have total : beforeYear (yoe + era * 400 + 1) + doy = z := by
    rw [before_cycle era yoe top]; omega
  have few : doy < 366 := by omega
  have leap : doy = 365 → (yoe + 1) % 4 = 0 ∧ ((yoe + 1) % 100 ≠ 0 ∨ yoe = 399) := fun h => leap (by omega)
  obtain ⟨eleven, _⟩ := year_month doy few
  clear he hyoe hdoy starts ends
  have split : doy < 306 ∨ 306 ≤ doy := by omega
  rcases split with early | late
  · have ten : mp < 10 := by omega
    rw [ite_eq_left ten] at hm
    rw [ite_eq_right (by omega)] at hy
    rw [Nat.add_zero] at hy
    have pos : 1 ≤ y := by
      refine Nat.pos_of_ne_zero fun z0 => ?_
      have e : beforeYear (yoe + era * 400 + 1) = 0 := by rw [← hy, z0]; rfl
      omega
    rw [← hy] at total
    have step : beforeYear (y + 1) = beforeYear y + 337 + monthDays y 2 := by
      rw [beforeYear, ite_eq_right (by omega), monthDays, ite_eq_left rfl]; split <;> omega
    clear hy leap
    obtain ⟨-, -, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12⟩ := months_before y
    obtain ⟨-, -, thirty, more⟩ := month_lengths y
    have cases : mp = 0 ∨ mp = 1 ∨ mp = 2 ∨ mp = 3 ∨ mp = 4 ∨ mp = 5 ∨ mp = 6 ∨ mp = 7 ∨ mp = 8 ∨ mp = 9 := by omega
    rcases cases with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp only [Nat.zero_add, Nat.reduceAdd] at hm <;> subst hm
    · rw [more 3 (by omega), m3]; omega
    · rw [thirty 4 (by omega), m4]; omega
    · rw [more 5 (by omega), m5]; omega
    · rw [thirty 6 (by omega), m6]; omega
    · rw [more 7 (by omega), m7]; omega
    · rw [more 8 (by omega), m8]; omega
    · rw [thirty 9 (by omega), m9]; omega
    · rw [more 10 (by omega), m10]; omega
    · rw [thirty 11 (by omega), m11]; omega
    · rw [more 12 (by omega), m12]; omega
  · rw [ite_eq_right (by omega)] at hm
    rw [ite_eq_left (by omega)] at hy
    rw [← hy] at total
    have cases : mp = 10 ∨ mp = 11 := by omega
    obtain ⟨m1, m2, -⟩ := months_before y
    obtain ⟨feb, full, -, more⟩ := month_lengths y
    rcases cases with h | h <;> subst h <;> simp only [Nat.reduceSub] at hm <;> subst hm
    · rw [more 1 (by omega), m1]; omega
    · rw [m2]
      have full : doy = 365 → monthDays y 2 = 29 := fun h => full (by
        obtain ⟨a, b⟩ := leap h
        refine ⟨by omega, ?_⟩
        rcases b with g | g
        · left; omega
        · right; omega)
      have pos : 1 ≤ y := by omega
      clear hy leap
      omega

end AuthzProof.ContextJson
