module
public import AuthzProof.JsonTime
public import AuthzProof.JsonDecimal

/-! The instant that an RFC 3339 spelling denotes, and the span that a duration denotes. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do

set_option linter.deprecated.syntax false

namespace AuthzProof.JsonClock
open Triple JsonDigits JsonDecimal

abbrev Bytes := List Std.U8

/-- A reader returns the one meaning of its text, or `Malformed` when there is none. -/
inductive Parsed {α : Type} (means : α → Prop) : core.result.Result α wire.DecodeError → Prop
  | value {a} (h : means a) : Parsed means (.Ok a)
  | malformed (none : ¬ ∃ a, means a) : Parsed means (.Err .Malformed)

theorem Parsed.unique {α : Type} {means : α → Prop} (one : ∀ a b, means a → means b → a = b)
    {r r'} (h : Parsed means r) (h' : Parsed means r') : r = r' := by
  cases h with
  | value a => cases h' with
    | value b => rw [one _ _ a b]
    | malformed no => exact (no ⟨_, a⟩).elim
  | malformed no => cases h' with
    | value b => exact (no ⟨_, b⟩).elim
    | malformed _ => rfl

/-! ## Digits -/

/-- A nonempty row of digits and its number. -/
def Decimal (l : Bytes) (n : Int) : Prop := l ≠ [] ∧ Digits l ∧ n = number l

theorem digits_exact (l : Slice Std.U8) :
    ⦃⌜l.val.length ≤ 18⌝⦄ json.scalar.parse_u64_digits l
    ⦃⇓ r => ⌜(∀ v, r = some v → Decimal l.val v.val) ∧ (r = none → ¬ (l.val ≠ [] ∧ Digits l.val))⌝⦄ := by
  refine total_iff.mpr fun short => total (P := True) ?_ trivial
  have walk : ∀ iter acc, iter.remaining = l.val → acc.val = 0 →
      ⦃⌜True⌝⦄ json.scalar.parse_u64_digits_loop iter acc
      ⦃⇓ r => ⌜(∀ v, r = some v → Digits l.val ∧ v.val = number l.val) ∧
        (r = none → ¬ Digits l.val)⌝⦄ := fun iter acc hi ha => loop_total
    (body := fun (s : core.slice.iter.Iter Std.U8 × Std.U64) => json.scalar.parse_u64_digits_loop.body s.1 s.2)
    (fun s => ∃ seen, l.val = seen ++ s.1.remaining ∧ Digits seen ∧ s.2.val = number seen)
    (fun s => s.1.remaining.length) _
    (by
      rintro ⟨⟨remaining⟩, acc⟩ ⟨seen, split, all, value⟩
      dsimp only at split value ⊢
      unfold json.scalar.parse_u64_digits_loop.body
      cases remaining with
      | nil =>
        rw [List.append_nil] at split
        mvcgen <;> grind
      | cons x xs =>
        have few : seen.length ≤ 17 := by have := congrArg List.length split; simp at this; omega
        have small : number seen < 10 ^ 17 :=
          Nat.lt_of_lt_of_le (number_lt all) (Nat.pow_le_pow_right (by decide) few)
        have push := number_push seen x
        have grow : 48 ≤ x.val → x.val ≤ 57 → Digits (seen ++ [x]) := all.push
        have again : l.val = (seen ++ [x]) ++ xs := by simp [split]
        have here : x ∈ l.val := by simp [split]
        have bad : ¬ (48 ≤ x.val ∧ x.val ≤ 57) → ¬ Digits l.val := fun no every => no (every x here)
        mvcgen <;> try grind)
    (iter, acc) ⟨[], by simp [hi], (fun _ h => nomatch h), by simp [ha, number]⟩ (by simp [LoopBound.steps])
  unfold json.scalar.parse_u64_digits Decimal
  mvcgen [walk] <;> grind

theorem digits_i64_exact (l : Slice Std.U8) :
    ⦃⌜l.val.length ≤ 18⌝⦄ json.scalar.parse_digits_i64 l
    ⦃⇓ r => ⌜(∀ v, r = some v → Decimal l.val v.val) ∧ (r = none → ¬ (l.val ≠ [] ∧ Digits l.val))⌝⦄ := by
  refine total_iff.mpr fun short => total (P := True) ?_ trivial
  unfold json.scalar.parse_digits_i64
  refine cut _ (total_iff.mpr fun _ => total (digits_exact l) short) fun r post => ?_
  cases r with
  | none => exact total_iff.mpr fun _ => ⟨_, rfl, (fun _ e => nomatch e), fun _ => post.2 rfl⟩
  | some n =>
    have here := post.1 n rfl
    have small : n.val < 10 ^ 18 := by
      have := number_lt here.2.1
      have := Nat.pow_le_pow_right (show 0 < 10 by decide) short
      have := here.2.2
      omega
    mvcgen <;> grind [signed_val]

/-- Between one and nine digits after the point, as nanoseconds. -/
def Nanos (l : Bytes) (n : Int) : Prop :=
  l ≠ [] ∧ l.length ≤ 9 ∧ Digits l ∧ n = (number l * 10 ^ (9 - l.length) : Nat)

theorem nanos_exact (l : Slice Std.U8) :
    ⦃⌜True⌝⦄ json.scalar.parse_nanos l
    ⦃⇓ r => ⌜(∀ v, r = some v → Nanos l.val v.val) ∧ (r = none → ¬ ∃ n, Nanos l.val n)⌝⦄ := by
  have grown : ∀ v k, k.val = l.val.length → k.val ≤ 9 → Digits l.val → v.val = ((number l.val : Nat) : Int) →
      ⦃⌜True⌝⦄ json.scalar.parse_nanos_loop v k
      ⦃⇓ r => ⌜r.val = (number l.val * 10 ^ (9 - l.val.length) : Nat)⌝⦄ :=
    fun v k a b c d => loop_total
    (body := fun (s : Std.I64 × Std.Usize) => json.scalar.parse_nanos_loop.body s.1 s.2)
    (fun s => ∃ j, s.2.val = l.val.length + j ∧ s.2.val ≤ 9 ∧ s.1.val = (number l.val * 10 ^ j : Nat))
    (fun s => 9 - s.2.val) _
    (by
      rintro ⟨v, k⟩ ⟨j, a, b, value⟩
      dsimp only at *
      have small : number l.val * 10 ^ j < 10 ^ 9 := by
        have one := Nat.mul_lt_mul_of_pos_right (number_lt c) (Nat.pow_pos (n := j) (show 0 < 10 by decide))
        rw [← Nat.pow_add] at one
        exact Nat.lt_of_lt_of_le one (Nat.pow_le_pow_right (by decide) (by omega))
      have next : number l.val * 10 ^ (j + 1) = number l.val * 10 ^ j * 10 := by rw [Nat.pow_succ, Nat.mul_assoc]
      have last : k.val = 9 → 9 - l.val.length = j := fun _ => by omega
      unfold json.scalar.parse_nanos_loop.body
      mvcgen <;> grind)
    (v, k) ⟨0, by simpa using a, b, by rw [Nat.pow_zero, Nat.mul_one]; exact d⟩ (by simp only [LoopBound.steps]; grind)
  unfold json.scalar.parse_nanos Nanos
  refine cut (fun b => b = true ↔ l.val = []) (by mvcgen; simp) fun b empty => ?_
  refine arms (fun h => total_iff.mpr fun _ => ⟨_, rfl, (fun _ e => nomatch e), fun _ ⟨_, h', _⟩ => h' (empty.mp h)⟩) fun h => ?_
  have some' : l.val ≠ [] := fun e => h (empty.mpr e)
  refine arms (fun h => total_iff.mpr fun _ => ⟨_, rfl, (fun _ e => nomatch e), fun _ ⟨_, _, h', _⟩ => by
    have : 9 < l.len.val := h
    simp at this; omega⟩) fun h => ?_
  have few : l.val.length ≤ 9 := by have : ¬ 9 < l.len.val := h; simpa using this
  refine cut _ (total_iff.mpr fun _ => total (digits_i64_exact l) (by omega)) fun r post => ?_
  cases r with
  | none => exact total_iff.mpr fun _ => ⟨_, rfl, (fun _ e => nomatch e), fun _ ⟨_, a, _, b, _⟩ => post.2 rfl ⟨a, b⟩⟩
  | some v =>
    have here := post.1 v rfl
    refine cut _ (grown v l.len (by simp) (by simpa using few) here.2.1 here.2.2) fun w hw => ?_
    refine total_iff.mpr fun _ => ⟨_, rfl, fun _ e => ?_, fun e => nomatch e⟩
    cases e
    exact ⟨some', few, here.2.1, hw⟩

/-- The `n` bytes from `i`. -/
def part (l : Bytes) (i n : Nat) : Bytes := (l.drop i).take n

theorem slice_exact (l : Slice Std.U8) (start len : Std.Usize)
    (inside : start.val + len.val ≤ l.val.length) (few : len.val ≤ 4) :
    ⦃⌜True⌝⦄ json.scalar.parse_slice_i64 l start len
    ⦃⇓ r => ⌜Parsed (fun v : Std.I64 => Decimal (part l.val start.val len.val) v.val) r⌝⦄ := by
  unfold json.scalar.parse_slice_i64
  refine cut _ (total_iff.mpr fun _ => total (split_at_spec l start) (by omega)) fun a ha => ?_
  refine cut _ (total_iff.mpr fun _ => total (split_at_spec a.2 len) (by rw [ha.2]; simp; omega)) fun b hb => ?_
  have seg : b.1.val = part l.val start.val len.val := by rw [hb.1, ha.2]; rfl
  refine cut _ (total_iff.mpr fun _ => total (digits_i64_exact b.1) (by rw [hb.1]; simp; omega)) fun r post => ?_
  rw [seg] at post
  cases r with
  | none => exact total_iff.mpr fun _ => ⟨_, rfl, .malformed fun ⟨_, h⟩ => post.2 rfl ⟨h.1, h.2.1⟩⟩
  | some v => exact total_iff.mpr fun _ => ⟨_, rfl, .value (post.1 v rfl)⟩

/-- The byte at `i` is `n`. -/
def At (l : Bytes) (i n : Nat) : Prop := ∃ b, l[i]? = some b ∧ b.val = n

theorem At.unique {l i m n} (h : At l i m) (h' : At l i n) : m = n := by
  obtain ⟨a, x, rfl⟩ := h
  obtain ⟨b, y, rfl⟩ := h'
  rw [Option.some.inj (x.symm.trans y)]

theorem at_iff {l : Bytes} {i : Nat} {b : Std.U8} (read : l[i]? = some b) (n : Nat) : At l i n ↔ b.val = n :=
  ⟨fun ⟨_, h, e⟩ => Option.some.inj (h.symm.trans read) ▸ e, fun e => ⟨b, read, e⟩⟩

/-- Two digits no greater than `most`. -/
def Clock (l : Bytes) (i most : Nat) : Prop := Digits (part l i 2) ∧ number (part l i 2) ≤ most

/-- An offset from UTC in seconds: `Z`, or a sign with hours and minutes. -/
inductive Zone (z : Bytes) : Int → Prop
  | utc (one : z.length = 1) (mark : At z 0 90) : Zone z 0
  | east {v : Int} (six : z.length = 6) (sign : At z 0 43) (colon : At z 3 58)
      (hours : Clock z 1 23) (minutes : Clock z 4 59)
      (value : v = number (part z 1 2) * 3600 + number (part z 4 2) * 60) : Zone z v
  | west {v : Int} (six : z.length = 6) (sign : At z 0 45) (colon : At z 3 58)
      (hours : Clock z 1 23) (minutes : Clock z 4 59)
      (value : v = -(number (part z 1 2) * 3600 + number (part z 4 2) * 60)) : Zone z v

theorem Zone.unique {z a b} (h : Zone z a) (h' : Zone z b) : a = b := by
  cases h <;> cases h' <;> first
    | rfl
    | omega
    | exact absurd (At.unique (by assumption) (by assumption : At z 0 45)) (by decide)
    | exact absurd (At.unique (by assumption) (by assumption : At z 0 43)) (by decide)

theorem Zone.small {z v} (h : Zone z v) : -100000 < v ∧ v < 100000 := by
  cases h with
  | utc => decide
  | east _ _ _ h m _ => have := h.2; have := m.2; omega
  | west _ _ _ h m _ => have := h.2; have := m.2; omega

theorem part_length {l : Bytes} {i n : Nat} (h : i + n ≤ l.length) : (part l i n).length = n := by
  simp [part]; omega

/-- Read one row of digits, then everything after it. -/
theorem sliced {β : Type} {R : β → Prop} (l : Slice Std.U8) (start len : Std.Usize)
    (f : _ → Aeneas.Bounded.Result β) (inside : start.val + len.val ≤ l.val.length) (few : len.val ≤ 4)
    (no : (¬ Digits (part l.val start.val len.val)) → ⦃⌜True⌝⦄ f (.Break (.Err .Malformed)) ⦃⇓ r => ⌜R r⌝⦄)
    (yes : ∀ v : Std.I64, Digits (part l.val start.val len.val) → v.val = number (part l.val start.val len.val) →
      number (part l.val start.val len.val) < 10 ^ len.val →
      ⦃⌜True⌝⦄ f (.Continue v) ⦃⇓ r => ⌜R r⌝⦄) (some' : 0 < len.val) :
    ⦃⌜True⌝⦄ (json.scalar.parse_slice_i64 l start len >>= fun r =>
      core.result.Result.Insts.CoreOpsTry.branch r >>= f) ⦃⇓ r => ⌜R r⌝⦄ := by
  have size := part_length inside
  have present : part l.val start.val len.val ≠ [] := fun e => by rw [e] at size; simp at size; omega
  refine cut _ (slice_exact l start len inside few) fun r hr => ?_
  cases hr with
  | malformed none =>
    exact no fun all => by
      have low := number_lt all
      rw [size] at low
      have big := Nat.pow_le_pow_right (show 0 < 10 by decide) few
      exact none ⟨⟨number (part l.val start.val len.val), by have := i64_half; omega⟩, present, all, rfl⟩
  | @value v h => exact yes v h.2.1 h.2.2 (by have := number_lt h.2.1; rwa [size] at this)

/-- Return the refusal once no meaning is possible. -/
macro "refuse " t:term : tactic => `(tactic| exact total_iff.mpr fun _ => ⟨_, rfl, Parsed.malformed $t⟩)

set_option hygiene false in
/-- Everything after the sign of an offset of six bytes. -/
macro "offset_steps" : tactic => `(tactic| (
  refine cut _ (total_iff.mpr fun _ => total (slice_index_spec z ⟨3, by decide⟩) (by simp; omega)) fun mark hm => ?_
  refine arms (fun colon => ?_) fun colon => ?_
  · have colon : At z.val 3 58 := ⟨mark, hm, congrArg UScalar.val colon⟩
    refine sliced z _ _ _ (by simp; omega) (by simp) (fun no => ?_) (fun hours dh vh _ => ?_) (by simp)
    · refuse fun ⟨_, h⟩ => no (shape h).2.1.1
    refine sliced z _ _ _ (by simp; omega) (by simp) (fun no => ?_) (fun minutes dm vm _ => ?_) (by simp)
    · refuse fun ⟨_, h⟩ => no (shape h).2.2.1
    dsimp only at dh vh dm vm
    refine arms (fun late => ?_) fun okh => ?_
    · refuse fun ⟨_, h⟩ => by
        have := (shape h).2.1.2
        have : 23 < hours.val := late
        omega
    refine arms (fun late => ?_) fun okm => ?_
    · refuse fun ⟨_, h⟩ => by
        have := (shape h).2.2.2
        have : 59 < minutes.val := late
        omega
    have okh : ¬ 23 < hours.val := okh
    have okm : ¬ 59 < minutes.val := okm
    have ch : Clock z.val 1 23 := ⟨dh, by omega⟩
    have cm : Clock z.val 4 59 := ⟨dm, by omega⟩
    refine cut _ (total_iff.mpr fun _ => total (imul_spec hours _) (by dsimp only; omega)) fun a ha => ?_
    refine cut _ (total_iff.mpr fun _ => total (imul_spec minutes _) (by dsimp only; omega)) fun b hb => ?_
    dsimp only at ha hb
    refine cut _ (total_iff.mpr fun _ => total (iadd_spec a b) (by omega)) fun c hc => ?_
    refine arms (fun neg => ?_) fun pos => ?_
    · refine cut _ (total_iff.mpr fun _ => total (isub_spec _ c) (by dsimp only; omega)) fun d hd => ?_
      dsimp only at hd
      refine total_iff.mpr fun _ => ⟨_, rfl, .value ?_⟩
      exact Zone.west six ⟨_, read, congrArg UScalar.val neg⟩ colon ch cm (by omega)
    · refine total_iff.mpr fun _ => ⟨_, rfl, .value ?_⟩
      have east := sign.resolve_right fun e => pos (UScalar.val_inj e)
      exact Zone.east six ⟨_, read, east⟩ colon ch cm (by omega)
  · refuse fun ⟨_, h⟩ => colon (UScalar.val_inj ((at_iff hm _).mp (shape h).1))))

set_option maxHeartbeats 1000000 in
theorem zone_exact (z : Slice Std.U8) :
    ⦃⌜True⌝⦄ json.scalar.parse_zone z ⦃⇓ r => ⌜Parsed (fun v : Std.I64 => Zone z.val v.val) r⌝⦄ := by
  have len : z.len.val = z.val.length := by simp
  have half := i64_half
  have signed (first : Std.U8) (read : z.val[0]? = some first) (six : z.val.length = 6) :
      ¬ (first.val = 43 ∨ first.val = 45) → ¬ ∃ v : Std.I64, Zone z.val v.val := by
    rintro no ⟨v, h⟩
    generalize v.val = w at h
    cases h with
    | utc one => omega
    | east _ s => exact no (.inl ((at_iff read _).mp s))
    | west _ s => exact no (.inr ((at_iff read _).mp s))
  have shape (six : z.val.length = 6) {v : Std.I64} (h : Zone z.val v.val) : At z.val 3 58 ∧ Clock z.val 1 23 ∧ Clock z.val 4 59 := by
    generalize v.val = w at h
    cases h with
    | utc one => omega
    | east _ _ c h m _ => exact ⟨c, h, m⟩
    | west _ _ c h m _ => exact ⟨c, h, m⟩
  have sized {n : Nat} {bound} (h : z.len = (⟨n, bound⟩ : Std.Usize)) : z.val.length = n := by
    rw [← len, h]
  have unsized {n : Nat} {bound} (h : ¬ z.len = (⟨n, bound⟩ : Std.Usize)) : z.val.length ≠ n := fun e =>
    h (UScalar.val_inj (len.trans e))
  have lengths {v : Std.I64} (h : Zone z.val v.val) : z.val.length = 1 ∨ z.val.length = 6 := by
    generalize v.val = w at h
    cases h <;> simp [*]
  unfold json.scalar.parse_zone
  dsimp only
  refine arms (fun one => ?_) fun notOne => ?_
  · have one := sized one
    refine cut _ (total_iff.mpr fun _ => total (slice_index_spec z ⟨0, by decide⟩) (by simp; omega)) fun first read => ?_
    refine arms (fun mark => ?_) fun mark => ?_
    · exact total_iff.mpr fun _ => ⟨_, rfl, .value (.utc one ⟨first, read, congrArg UScalar.val mark⟩)⟩
    refine arms (fun six => absurd (sized six) (by omega)) fun _ => ?_
    refuse fun ⟨v, h⟩ => by
      generalize v.val = w at h
      cases h with
      | utc _ m => exact mark (UScalar.val_inj ((at_iff read _).mp m))
      | east six => omega
      | west six => omega
  refine arms (fun six => ?_) fun notSix => ?_
  · have six := sized six
    refine cut _ (total_iff.mpr fun _ => total (slice_index_spec z ⟨0, by decide⟩) (by simp; omega)) fun first read => ?_
    have shape {v : Std.I64} := @shape six v
    split
    case h_1 | h_2 =>
      rename_i bound
      rw [bind_ok]
      refine arms (fun _ => ?_) fun h => absurd rfl h
      have sign : UScalar.val (⟨_, bound⟩ : Std.U8) = 43 ∨ UScalar.val (⟨_, bound⟩ : Std.U8) = 45 := by simp
      offset_steps
    case h_3 no no' =>
      rw [bind_ok]
      refine arms (fun h => nomatch h) fun _ => ?_
      refuse signed first read six fun s => s.elim
        (fun e => no (e ▸ first.bound) (UScalar.val_inj e)) fun e => no' (e ▸ first.bound) (UScalar.val_inj e)
  · refuse fun ⟨_, h⟩ => (lengths h).elim (unsized notOne) (unsized notSix)

/-! ## The calendar -/

abbrev Leap (y : Nat) : Prop := y % 4 = 0 ∧ (y % 100 ≠ 0 ∨ y % 400 = 0)

def monthDays (y m : Nat) : Nat :=
  if m = 2 then (if Leap y then 29 else 28) else if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30 else 31

/-- Days from the first day of year 1 to the first day of year `y`. -/
def beforeYear : Nat → Nat
  | 0 => 0
  | y + 1 => beforeYear y + if y = 0 then 0 else if Leap y then 366 else 365

/-- Days from the first day of the year to the first day of month `m`. -/
def beforeMonth (y : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => beforeMonth y m + if m = 0 then 0 else monthDays y m

theorem beforeYear_closed (n : Nat) :
    (beforeYear (n + 1) : Int) = n * 365 + n / 4 - n / 100 + n / 400 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [beforeYear, Int.natCast_add, ih]
    split
    · omega
    · split <;> omega

theorem epoch : beforeYear 1970 = 719162 := by
  have : (beforeYear 1970 : Int) = _ := beforeYear_closed 1969
  omega

theorem beforeMonth_small (y m : Nat) : beforeMonth y m ≤ 31 * m := by
  induction m with
  | zero => exact Nat.le_refl _
  | succ m ih => rw [beforeMonth, monthDays]; split <;> (try split) <;> (try split) <;> omega

theorem remainder (y n : Nat) (year d : Std.I64) (h : year.val = y) (hd : d.val = n) (pos : 0 < n) :
    ⦃⌜True⌝⦄ (year % d : Aeneas.Bounded.Result Std.I64) ⦃⇓ r => ⌜r.val = 0 ↔ y % n = 0⌝⦄ := by
  refine total_iff.mpr fun _ => ?_
  obtain ⟨r, run, e⟩ := total (imod_spec year d) (by omega)
  refine ⟨r, run, ?_⟩
  rw [e, h, hd, Int.tmod_eq_emod_of_nonneg (by omega), ← Int.natCast_emod]
  omega

theorem year_exact (year : Std.I64) (low : 1 ≤ year.val) (high : year.val < 100000) :
    ⦃⌜True⌝⦄ json.scalar.days_before_year year ⦃⇓ r => ⌜r.val = beforeYear year.val.toNat⌝⦄ := by
  obtain ⟨n, hn⟩ : ∃ n : Nat, year.val = n + 1 := ⟨(year.val - 1).toNat, by omega⟩
  have closed := beforeYear_closed n
  rw [show year.val.toNat = n + 1 from by omega]
  unfold json.scalar.days_before_year
  mvcgen <;> grind

theorem month_exact (y : Nat) (month feb : Std.I64) (low : 1 ≤ month.val) (high : month.val ≤ 12)
    (second : feb.val = monthDays y 2) :
    ⦃⌜True⌝⦄ json.scalar.sum_month_days month feb ⦃⇓ r => ⌜r.val = beforeMonth y month.val.toNat⌝⦄ := by
  have small : (IScalar.hcast .Usize month).val = month.val := by
    simp only [IScalar.hcast, UScalar.wrap, usize_size]; omega
  have walk : ∀ limit : Std.Usize, limit.val = month.val → ⦃⌜True⌝⦄
      json.scalar.sum_month_days_loop feb ⟨0, by decide⟩ ⟨1, by decide⟩ limit
      ⦃⇓ r => ⌜r.val = beforeMonth y month.val.toNat⌝⦄ := fun limit e => loop_total
    (body := fun (s : Std.I64 × Std.Usize) => json.scalar.sum_month_days_loop.body feb limit s.1 s.2)
    (fun s => 1 ≤ s.2.val ∧ s.2.val ≤ limit.val ∧ s.1.val = beforeMonth y s.2.val) (fun s => 12 - s.2.val) _
    (by
      rintro ⟨v, k⟩ ⟨a, b, value⟩
      dsimp only at *
      have next : beforeMonth y (k.val + 1) = beforeMonth y k.val + monthDays y k.val := by
        rw [beforeMonth, ite_eq_right (by omega)]
      have low := beforeMonth_small y k.val
      have few : monthDays y k.val ≤ 31 := by unfold monthDays; split <;> (try split) <;> omega
      have long : ∀ n, k.val = n → n = 1 ∨ n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 8 ∨ n = 10 ∨ n = 12 →
          monthDays y k.val = 31 := fun n e h => by unfold monthDays; split <;> (try split) <;> omega
      have less : ∀ n, k.val = n → n = 4 ∨ n = 6 ∨ n = 9 ∨ n = 11 →
          monthDays y k.val = 30 := fun n e h => by unfold monthDays; split <;> (try split) <;> omega
      have ends : ¬ k.val < limit.val → k.val = month.val.toNat := by omega
      unfold json.scalar.sum_month_days_loop.body
      mvcgen
      all_goals first
        | (have := long _ (by assumption) (by decide); grind)
        | (have := less _ (by assumption) (by decide); grind)
        | grind
        | (have : k.val = 2 := by grind
           grind))
    (⟨0, by decide⟩, ⟨1, by decide⟩) ⟨Nat.le_refl _, by simp; omega, rfl⟩ (by simp only [LoopBound.steps]; grind)
  unfold json.scalar.sum_month_days
  exact cut (fun l : Std.Usize => l.val = month.val) (total_iff.mpr fun _ => ⟨_, rfl, small⟩) walk

/-- The digits from `start`, as nanoseconds, and where they end. -/
theorem fraction_exact (l : Slice Std.U8) (start : Std.Usize) (short : Short l) (inside : start.val ≤ l.val.length) :
    ⦃⌜True⌝⦄ json.scalar.parse_fraction l start
    ⦃⇓ r => ⌜Parsed (fun p : Std.Usize × Std.I64 => p.1.val = start.val + (run (l.val.drop start.val)).length ∧
      Nanos (run (l.val.drop start.val)) p.2.val) r⌝⦄ := by
  have walk : ⦃⌜True⌝⦄ json.scalar.parse_fraction_loop l start
      ⦃⇓ r => ⌜r.val = start.val + (run (l.val.drop start.val)).length⌝⦄ := loop_total
    (fun i => i.val ≤ l.val.length ∧ start.val ≤ i.val ∧
      i.val + (run (l.val.drop i.val)).length = start.val + (run (l.val.drop start.val)).length)
    (fun i => l.val.length - i.val) _
    (by
      rintro i ⟨inside, _, place⟩
      have none : l.val.length ≤ i.val → run (l.val.drop i.val) = [] := fun h => by
        rw [List.drop_eq_nil_iff.mpr h]; rfl
      have yes : ∀ x : Std.U8, l.val[i.val]? = some x → 48 ≤ x.val ∧ x.val ≤ 57 →
          run (l.val.drop i.val) = x :: run (l.val.drop (i.val + 1)) := fun x h d => by
        rw [drop_at h, run_yes d]
      have no : ∀ x : Std.U8, l.val[i.val]? = some x → ¬ (48 ≤ x.val ∧ x.val ≤ 57) →
          run (l.val.drop i.val) = [] := fun x h d => by
        rw [drop_at h, run_no d]
      unfold json.scalar.parse_fraction_loop.body
      mvcgen <;> grind)
    start ⟨inside, Nat.le_refl _, rfl⟩ (by simp only [LoopBound.steps]; grind)
  have room := run_length_le (l.val.drop start.val)
  rw [List.length_drop] at room
  unfold json.scalar.parse_fraction
  refine cut _ walk fun pos hp => ?_
  refine cut _ (total_iff.mpr fun _ => total (split_at_spec l pos) (by omega)) fun a ha => ?_
  refine cut _ (total_iff.mpr fun _ => total (split_at_spec a.1 start) (by rw [ha.1]; simp; omega)) fun b hb => ?_
  have seg : b.2.val = run (l.val.drop start.val) := by
    rw [hb.2, ha.1, List.drop_take, show pos.val - start.val = (run (l.val.drop start.val)).length from by omega]
    conv => lhs; arg 2; rw [← run_append_digits (l.val.drop start.val)]
    simp
  refine cut _ (nanos_exact b.2) fun r post => ?_
  rw [seg] at post
  cases r with
  | none => exact total_iff.mpr fun _ => ⟨_, rfl, .malformed fun ⟨_, h⟩ => post.2 rfl ⟨_, h.2⟩⟩
  | some v => exact total_iff.mpr fun _ => ⟨_, rfl, .value ⟨hp, post.1 v rfl⟩⟩

/-! ## Timestamps -/

/-- The nanoseconds written after the seconds, and the zone that follows them. -/
inductive Subsecond (raw : Bytes) : Int → Bytes → Prop
  | none (plain : ¬ At raw 19 46) : Subsecond raw 0 (raw.drop 19)
  | digits {ns} (point : At raw 19 46) (value : Nanos (run (raw.drop 20)) ns) :
      Subsecond raw ns (JsonRules.digits (raw.drop 20))

theorem Subsecond.unique {raw a b x y} (h : Subsecond raw a x) (h' : Subsecond raw b y) : a = b ∧ x = y := by
  cases h with
  | none no => cases h' with
    | none _ => exact ⟨rfl, rfl⟩
    | digits yes _ => exact (no yes).elim
  | digits yes v => cases h' with
    | none no => exact (no yes).elim
    | digits _ w => exact ⟨v.2.2.2.trans w.2.2.2.symm, rfl⟩

def yearOf (raw : Bytes) : Nat := number (part raw 0 4)
def monthOf (raw : Bytes) : Nat := number (part raw 5 2)
def dayOf (raw : Bytes) : Nat := number (part raw 8 2)

/-- `YYYY-MM-DDTHH:MM:SS`, with a real calendar date and a time without leap seconds. -/
structure Civil (raw : Bytes) : Prop where
  long : 20 ≤ raw.length
  marks : At raw 4 45 ∧ At raw 7 45 ∧ At raw 10 84 ∧ At raw 13 58 ∧ At raw 16 58
  digits : Digits (part raw 0 4) ∧ Digits (part raw 5 2) ∧ Digits (part raw 8 2)
  year : yearOf raw ≠ 0
  month : 1 ≤ monthOf raw ∧ monthOf raw ≤ 12
  day : 1 ≤ dayOf raw ∧ dayOf raw ≤ monthDays (yearOf raw) (monthOf raw)
  hour : Clock raw 11 23
  minute : Clock raw 14 59
  second : Clock raw 17 59

/-- Seconds from the Unix epoch to the date and time written, before its offset. -/
def civilSeconds (raw : Bytes) : Int :=
  ((beforeYear (yearOf raw) : Int) - beforeYear 1970 + beforeMonth (yearOf raw) (monthOf raw) + dayOf raw - 1) * 86400 +
    number (part raw 11 2) * 3600 + number (part raw 14 2) * 60 + number (part raw 17 2)

theorem civil_sum (raw : Bytes) : civilSeconds raw =
    ((beforeYear (yearOf raw) : Int) - beforeYear 1970 + beforeMonth (yearOf raw) (monthOf raw) + dayOf raw - 1) *
      86400 + number (part raw 11 2) * 3600 + number (part raw 14 2) * 60 + number (part raw 17 2) := rfl

/-- The instant written, from the first second of year 1 to the last of year 9999. -/
def Timestamp (raw : Bytes) (secs ns : Int) : Prop :=
  Civil raw ∧ ∃ zone offset, Subsecond raw ns zone ∧ Zone zone offset ∧ secs = civilSeconds raw - offset ∧
    -62135596800 ≤ secs ∧ secs ≤ 253402300799

theorem Timestamp.unique {raw s n s' n'} (h : Timestamp raw s n) (h' : Timestamp raw s' n') : s = s' ∧ n = n' := by
  obtain ⟨_, _, _, sub, z, e, _⟩ := h
  obtain ⟨_, _, _, sub', z', e', _⟩ := h'
  obtain ⟨rfl, rfl⟩ := sub.unique sub'
  cases z.unique z'
  exact ⟨e.trans e'.symm, rfl⟩

theorem beforeYear_small {y : Nat} (h : y < 10000) : beforeYear y ≤ 3660000 := by
  cases y with
  | zero => decide
  | succ n => have := beforeYear_closed n; omega

abbrev StampMeaning (raw : Bytes) (p : Std.I64 × Std.I64) : Prop := Timestamp raw p.1.val p.2.val

theorem bad_fraction {raw : Bytes} (dot : At raw 19 46) (short : raw.length + 40 < UScalarTy.Usize.size)
    (none : ¬ ∃ p : Std.Usize × Std.I64, p.1.val = 20 + (run (raw.drop 20)).length ∧
      Nanos (run (raw.drop 20)) p.2.val) : ¬ ∃ p, StampMeaning raw p := by
  rintro ⟨⟨_, ns⟩, _, _, _, sub, _⟩
  have room := run_length_le (raw.drop 20)
  rw [List.length_drop] at room
  dsimp only at sub
  generalize h : ns.val = n at sub
  cases sub with
  | none no => exact no dot
  | digits _ value => exact none ⟨(⟨20 + (run (raw.drop 20)).length, by omega⟩, ns), rfl, h ▸ value⟩

theorem bad_zone {raw z : Bytes} {ns : Int} (sub : Subsecond raw ns z)
    (none : ¬ ∃ v : Std.I64, Zone z v.val) : ¬ ∃ p, StampMeaning raw p := by
  rintro ⟨_, _, _, offset, sub', zone, _⟩
  cases (sub.unique sub').2
  exact none ⟨⟨offset, by have := zone.small; have := i64_half; omega⟩, zone⟩

theorem bad_range {raw z : Bytes} {ns offset : Int} (sub : Subsecond raw ns z) (zone : Zone z offset)
    (out : civilSeconds raw - offset < -62135596800 ∨ 253402300799 < civilSeconds raw - offset) :
    ¬ ∃ p, StampMeaning raw p := by
  rintro ⟨_, _, _, _, sub', zone', e, low, high⟩
  cases (sub.unique sub').2
  cases zone.unique zone'
  omega

/-- One arithmetic step whose result fits. -/
macro "fit " spec:ident : tactic => `(tactic| (
  refine cut _ (total_iff.mpr fun _ => total ($spec _ _) (by (try dsimp only); omega)) fun x hx => ?_
  (try dsimp only at hx)))

set_option hygiene false in
/-- Everything after the zone has been set apart. -/
macro "zone_steps" : tactic => `(tactic| (
  refine cut _ (zone_exact zone) fun r hr => ?_
  cases hr with
  | malformed none => refuse bad_zone sub none
  | @value offset hz' =>
    have near := hz'.small
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have total' := civil_sum raw.val
    refine cut _ (month_exact (yearOf raw.val) _ _ (by (try dsimp only); omega) (by (try dsimp only); omega) febIs) fun a ha => ?_
    refine cut _ (year_exact year (by omega) (by omega)) fun b hb => ?_
    refine cut _ (year_exact _ (by (try dsimp only); omega) (by (try dsimp only); omega)) fun e he => ?_
    replace ha : a.val = beforeMonth (yearOf raw.val) (monthOf raw.val) :=
      ha.trans (congrArg (fun n => ((beforeMonth (yearOf raw.val) n : Nat) : Int)) (by (try dsimp only); omega))
    replace hb : b.val = beforeYear (yearOf raw.val) :=
      hb.trans (congrArg (fun n => ((beforeYear n : Nat) : Int)) (by omega))
    replace he : e.val = beforeYear 1970 := he
    fit isub_spec
    fit iadd_spec
    fit iadd_spec
    fit isub_spec
    fit imul_spec
    fit imul_spec
    fit iadd_spec
    fit imul_spec
    fit iadd_spec
    fit iadd_spec
    refine cut _ (total_iff.mpr fun _ => total (isub_spec _ _) (by omega)) fun secs hsecs => ?_
    have whole : secs.val = civilSeconds raw.val - offset.val := by omega
    refine arms (fun h => ?_) fun low' => ?_
    · refuse bad_range sub hz' (.inl (by have : secs.val < _ := h; dsimp only at this; omega))
    have low' : ¬ secs.val < _ := low'
    refine arms (fun h => ?_) fun high' => ?_
    · refuse bad_range sub hz' (.inr (by have : _ < secs.val := h; dsimp only at this; omega))
    have high' : ¬ _ < secs.val := high'
    dsimp only at low' high'
    exact total_iff.mpr fun _ => ⟨_, rfl, .value ⟨civil, _, _, sub, hz', whole, by (try dsimp only); omega, by (try dsimp only); omega⟩⟩))

set_option hygiene false in
/-- Everything after the digits of a known month: `most` is its last day. -/
macro "stamp_steps" : tactic => `(tactic| (
  refine arms (fun h => ?_) fun yearOk => ?_
  · refuse fun ⟨_, h', _⟩ => h'.year (by have := congrArg IScalar.val h; dsimp only at this; omega)
  have yearOk : yearOf raw.val ≠ 0 := fun e => yearOk (IScalar.val_inj (by (try dsimp only); omega))
  refine arms (fun h => ?_) fun low => ?_
  · refuse fun ⟨_, h', _⟩ => by have : day.val < 1 := h; have := h'.day.1; omega
  have low : ¬ day.val < 1 := low
  refine arms (fun h => ?_) fun high => ?_
  · refuse fun ⟨_, h', _⟩ => by
      have : _ < day.val := h
      try dsimp only at this
      have := h'.day.2
      omega
  have high : ¬ _ < day.val := high
  try dsimp only at high
  refine arms (fun h => ?_) fun hourOk => ?_
  · refuse fun ⟨_, h', _⟩ => by have : 23 < hour.val := h; have := h'.hour.2; omega
  have hourOk : ¬ 23 < hour.val := hourOk
  refine arms (fun h => ?_) fun minuteOk => ?_
  · refuse fun ⟨_, h', _⟩ => by have : 59 < minute.val := h; have := h'.minute.2; omega
  have minuteOk : ¬ 59 < minute.val := minuteOk
  refine arms (fun h => ?_) fun secondOk => ?_
  · refuse fun ⟨_, h', _⟩ => by have : 59 < second.val := h; have := h'.second.2; omega
  have secondOk : ¬ 59 < second.val := secondOk
  have civil : Civil raw.val := ⟨long, ⟨m1, m2, m3, m4, m5⟩, ⟨dy, dm, dd⟩, yearOk, monthOk,
    ⟨by omega, by omega⟩, ⟨dh, by omega⟩, ⟨dn, by omega⟩, ⟨ds, by omega⟩⟩
  have bYear := beforeYear_small (y := yearOf raw.val) (by omega)
  have bMonth := beforeMonth_small (yearOf raw.val) (monthOf raw.val)
  have start := epoch
  refine cut _ (total_iff.mpr fun _ => total (slice_index_spec raw ⟨19, by decide⟩) (by simp; omega)) fun point hp => ?_
  refine arms (fun dot => ?_) fun plain => ?_
  · have dot : At raw.val 19 46 := ⟨point, hp, congrArg UScalar.val dot⟩
    refine cut _ (fraction_exact raw ⟨20, by decide⟩ short (by simp; omega)) fun r hr => ?_
    cases hr with
    | malformed none => refuse bad_fraction dot (by have := usize_size; omega) none
    | @value p h =>
      obtain ⟨pos, ns⟩ := p
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      refine cut _ (total_iff.mpr fun _ => total (split_at_spec raw pos) (by
        have := run_length_le (raw.val.drop 20)
        have := h.1
        simp at *
        omega)) fun parts hz => ?_
      obtain ⟨_, zone⟩ := parts
      have sub : Subsecond raw.val ns.val zone.val := by
        have := Subsecond.digits dot h.2
        rwa [show zone.val = JsonRules.digits (raw.val.drop 20) from by
          rw [digits_drop, List.drop_drop]
          exact hz.2.trans (congrArg raw.val.drop h.1)]
      zone_steps
  · have plain : ¬ At raw.val 19 46 := fun h => plain (UScalar.val_inj ((at_iff hp _).mp h))
    refine cut _ (total_iff.mpr fun _ => total (split_at_spec raw ⟨19, by decide⟩) (by simp; omega)) fun parts hz => ?_
    obtain ⟨_, zone⟩ := parts
    have sub : Subsecond raw.val (⟨0, by decide⟩ : Std.I64).val zone.val := by
      have := Subsecond.none plain
      rwa [show zone.val = raw.val.drop 19 from hz.2]
    zone_steps))

set_option maxHeartbeats 8000000 in
theorem timestamp_exact (raw : Slice Std.U8) :
    ⦃⌜raw.val.length < 2 ^ 40⌝⦄ json.scalar.parse_timestamp raw
    ⦃⇓ r => ⌜Parsed (StampMeaning raw.val) r⌝⦄ := by
  refine total_iff.mpr fun small => total (P := True) ?_ trivial
  have short : Short raw := by have := usize_size; unfold Short; omega
  have len : raw.len.val = raw.val.length := by simp
  unfold json.scalar.parse_timestamp
  refine arms (fun h => ?_) fun long => ?_
  · refuse fun ⟨_, h', _⟩ => by have : raw.len.val < 20 := h; have := h'.long; omega
  have long : 20 ≤ raw.val.length := by have : ¬ raw.len.val < 20 := long; omega
  have mark (i : Std.Usize) (n : Nat) {bound} {β : Type} {R : β → Prop} (a b : Aeneas.Bounded.Result β)
      (inside : i.val < raw.val.length) (no : ¬ At raw.val i.val n → ⦃⌜True⌝⦄ a ⦃⇓ r => ⌜R r⌝⦄)
      (yes : At raw.val i.val n → ⦃⌜True⌝⦄ b ⦃⇓ r => ⌜R r⌝⦄) :
      ⦃⌜True⌝⦄ (Slice.index_usize raw i >>= fun x => if x != (⟨n, bound⟩ : Std.U8) then a else b)
      ⦃⇓ r => ⌜R r⌝⦄ := by
    refine cut _ (total_iff.mpr fun _ => total (slice_index_spec raw i) inside) fun x hx => ?_
    refine arms (fun h => no fun h' => ?_) fun h => yes ?_
    · exact (bne_iff_ne.mp h) (UScalar.val_inj ((at_iff hx _).mp h'))
    · exact ⟨x, hx, congrArg UScalar.val (by simpa using h)⟩
  refine mark _ _ _ _ (by simp; omega) (fun h => ?_) fun m1 => ?_
  · refuse fun ⟨_, h', _⟩ => h h'.marks.1
  refine mark _ _ _ _ (by simp; omega) (fun h => ?_) fun m2 => ?_
  · refuse fun ⟨_, h', _⟩ => h h'.marks.2.1
  refine mark _ _ _ _ (by simp; omega) (fun h => ?_) fun m3 => ?_
  · refuse fun ⟨_, h', _⟩ => h h'.marks.2.2.1
  refine mark _ _ _ _ (by simp; omega) (fun h => ?_) fun m4 => ?_
  · refuse fun ⟨_, h', _⟩ => h h'.marks.2.2.2.1
  refine mark _ _ _ _ (by simp; omega) (fun h => ?_) fun m5 => ?_
  · refuse fun ⟨_, h', _⟩ => h h'.marks.2.2.2.2
  refine sliced raw _ _ _ (by simp; omega) (by simp) (fun no => ?_) (fun year dy vy by' => ?_) (by simp)
  · refuse fun ⟨_, h, _⟩ => no h.digits.1
  refine sliced raw _ _ _ (by simp; omega) (by simp) (fun no => ?_) (fun month dm vm bm => ?_) (by simp)
  · refuse fun ⟨_, h, _⟩ => no h.digits.2.1
  refine sliced raw _ _ _ (by simp; omega) (by simp) (fun no => ?_) (fun day dd vd bd => ?_) (by simp)
  · refuse fun ⟨_, h, _⟩ => no h.digits.2.2
  refine sliced raw _ _ _ (by simp; omega) (by simp) (fun no => ?_) (fun hour dh vh bh => ?_) (by simp)
  · refuse fun ⟨_, h, _⟩ => no h.hour.1
  refine sliced raw _ _ _ (by simp; omega) (by simp) (fun no => ?_) (fun minute dn vn bn => ?_) (by simp)
  · refuse fun ⟨_, h, _⟩ => no h.minute.1
  refine sliced raw _ _ _ (by simp; omega) (by simp) (fun no => ?_) (fun second ds vs bs => ?_) (by simp)
  · refuse fun ⟨_, h, _⟩ => no h.second.1
  clear mark
  dsimp only at dy vy by' dm vm bm dd vd bd dh vh bh dn vn bn ds vs bs
  change year.val = yearOf raw.val at vy
  change month.val = monthOf raw.val at vm
  change day.val = dayOf raw.val at vd
  change yearOf raw.val < _ at by'
  refine cut _ (remainder (yearOf raw.val) 4 year ⟨4, by decide⟩ vy rfl (by decide)) fun four h4 => ?_
  share later every : (fun b : Bool => b = true ↔ Leap (yearOf raw.val)) => (Parsed (StampMeaning raw.val))
  · refine arms (fun h => ?_) fun h => ?_
    · have h4 := h4.mp (congrArg IScalar.val h)
      refine cut _ (remainder (yearOf raw.val) 100 year ⟨100, by decide⟩ vy rfl (by decide)) fun cent h100 => ?_
      refine arms (fun h => every _ ?_) fun h => ?_
      · have : ¬ yearOf raw.val % 100 = 0 := fun e => bne_iff_ne.mp h (IScalar.val_inj (h100.mpr e))
        simp [Leap, h4, this]
      have h100 := h100.mp (congrArg IScalar.val (by simpa using h))
      refine cut _ (remainder (yearOf raw.val) 400 year ⟨400, by decide⟩ vy rfl (by decide)) fun quad h400 => every _ ?_
      refine decide_eq_true_iff.trans ⟨fun e => ⟨h4, .inr (h400.mp (congrArg IScalar.val e))⟩,
        fun e => IScalar.val_inj (h400.mpr (e.2.resolve_left fun no => no h100))⟩
    · exact every _ ⟨fun e => (nomatch e), fun e => absurd (IScalar.val_inj (h4.mpr e.1)) h⟩
  intro leap leapIs
  tidy
  share months every : (fun f : Std.I64 => f.val = monthDays (yearOf raw.val) 2) => (Parsed (StampMeaning raw.val))
  · refine arms (fun h => every _ ?_) fun h => every _ ?_
    · rw [monthDays, ite_eq_left rfl, ite_eq_left (leapIs.mp h)]
      rfl
    · have : ¬ Leap (yearOf raw.val) := fun e => h (leapIs.mpr e)
      rw [monthDays, ite_eq_left rfl, ite_eq_right this]
      rfl
  intro feb febIs
  tidy
  have half := i64_half
  have febSmall : feb.val ≤ 29 := by rw [febIs, monthDays]; split <;> (try split) <;> omega
  split
  case h_13 a b c d f g h i j k l m =>
    have wrong : ¬ (1 ≤ monthOf raw.val ∧ monthOf raw.val ≤ 12) := fun ok => by
      have some' : month.val = 1 ∨ month.val = 2 ∨ month.val = 3 ∨ month.val = 4 ∨ month.val = 5 ∨ month.val = 6 ∨
          month.val = 7 ∨ month.val = 8 ∨ month.val = 9 ∨ month.val = 10 ∨ month.val = 11 ∨ month.val = 12 := by omega
      rcases some' with e | e | e | e | e | e | e | e | e | e | e | e <;> first
        | exact a (by decide) (IScalar.val_inj e)
        | exact b (by decide) (IScalar.val_inj e)
        | exact c (by decide) (IScalar.val_inj e)
        | exact d (by decide) (IScalar.val_inj e)
        | exact f (by decide) (IScalar.val_inj e)
        | exact g (by decide) (IScalar.val_inj e)
        | exact h (by decide) (IScalar.val_inj e)
        | exact i (by decide) (IScalar.val_inj e)
        | exact j (by decide) (IScalar.val_inj e)
        | exact k (by decide) (IScalar.val_inj e)
        | exact l (by decide) (IScalar.val_inj e)
        | exact m (by decide) (IScalar.val_inj e)
    refuse fun ⟨_, h', _⟩ => wrong h'.month
  all_goals
    dsimp only at vm
    have monthOk : 1 ≤ monthOf raw.val ∧ monthOf raw.val ≤ 12 := by omega
  case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 | h_7 =>
    have mostIs : monthDays (yearOf raw.val) (monthOf raw.val) = 31 := by
      unfold monthDays; split <;> (try split) <;> omega
    stamp_steps
  case h_8 | h_9 | h_10 | h_11 =>
    have mostIs : monthDays (yearOf raw.val) (monthOf raw.val) = 30 := by
      unfold monthDays; split <;> (try split) <;> omega
    stamp_steps
  case h_12 =>
    have mostIs : (monthDays (yearOf raw.val) (monthOf raw.val) : Int) = feb.val := by
      rw [febIs, show monthOf raw.val = 2 from by omega]
    stamp_steps

/-! ## Durations -/

def wholeOf (l : Bytes) : Bytes := l.takeWhile fun b => decide (b.val ≠ 46)
def pointOf (l : Bytes) : Bytes := l.dropWhile fun b => decide (b.val ≠ 46)

/-- Nothing, or a point with one to nine digits. -/
def Tail (l : Bytes) (ns : Int) : Prop := (l = [] ∧ ns = 0) ∨ (l ≠ [] ∧ Nanos l.tail ns)

/-- The magnitude written between an optional minus sign and the final `s`. -/
def spanOf (raw : Bytes) : Bytes := past (· == 45) raw.dropLast

/-- A signed number of seconds with at most nine decimal places, ended by `s`. The bound is that of
    `google.protobuf.Duration`; both parts carry the sign. -/
def Duration (raw : Bytes) (secs ns : Int) : Prop :=
  2 ≤ raw.length ∧ At raw (raw.length - 1) 115 ∧ (wholeOf (spanOf raw)).length ≤ 12 ∧
    ∃ s n, Decimal (wholeOf (spanOf raw)) s ∧ s ≤ 315576000000 ∧ Tail (pointOf (spanOf raw)) n ∧
      ((At raw 0 45 ∧ secs = -s ∧ ns = -n) ∨ (¬ At raw 0 45 ∧ secs = s ∧ ns = n))

theorem Tail.unique {l a b} (h : Tail l a) (h' : Tail l b) : a = b := by
  rcases h with ⟨e, rfl⟩ | ⟨e, h⟩ <;> rcases h' with ⟨e', rfl⟩ | ⟨e', h'⟩
  · rfl
  · exact (e' e).elim
  · exact (e e').elim
  · exact h.2.2.2.trans h'.2.2.2.symm

theorem Duration.unique {raw s n s' n'} (h : Duration raw s n) (h' : Duration raw s' n') : s = s' ∧ n = n' := by
  obtain ⟨_, _, _, a, b, d, _, t, k⟩ := h
  obtain ⟨_, _, _, a', b', d', _, t', k'⟩ := h'
  cases t.unique t'
  cases d.2.2.trans d'.2.2.symm
  rcases k with ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ <;> rcases k' with ⟨y, rfl, rfl⟩ | ⟨y, rfl, rfl⟩ <;>
    first | exact ⟨rfl, rfl⟩ | exact (x y).elim | exact (y x).elim

theorem wholeOf_append (l : Bytes) : wholeOf l ++ pointOf l = l := List.takeWhile_append_dropWhile

theorem dot_exact (l : Slice Std.U8) (short : Short l) :
    ⦃⌜True⌝⦄ json.scalar.find_dot l ⦃⇓ r => ⌜r.val = (wholeOf l.val).length⌝⦄ := by
  unfold json.scalar.find_dot
  refine loop_total (body := fun i => json.scalar.find_dot_loop.body l i)
    (fun i => i.val ≤ l.val.length ∧ i.val + (wholeOf (l.val.drop i.val)).length = (wholeOf l.val).length)
    (fun i => l.val.length - i.val) _
    (by
      rintro i ⟨inside, place⟩
      have none : l.val.length ≤ i.val → wholeOf (l.val.drop i.val) = [] := fun h => by
        rw [List.drop_eq_nil_iff.mpr h]; rfl
      have yes : ∀ x : Std.U8, l.val[i.val]? = some x → x.val ≠ 46 →
          wholeOf (l.val.drop i.val) = x :: wholeOf (l.val.drop (i.val + 1)) := fun x h d => by
        rw [drop_at h]; exact List.takeWhile_cons_of_pos (decide_eq_true d)
      have no : ∀ x : Std.U8, l.val[i.val]? = some x → x.val = 46 → wholeOf (l.val.drop i.val) = [] := fun x h d => by
        rw [drop_at h]; exact List.takeWhile_cons_of_neg fun e => of_decide_eq_true e d
      unfold json.scalar.find_dot_loop.body
      mvcgen <;> (try simp only [Primitives.uscalar_eq_iff] at *) <;> grind)
    ⟨0, by decide⟩ ⟨Nat.zero_le _, by simp⟩ (by simp only [LoopBound.steps]; grind)

theorem tail_exact (l : Slice Std.U8) :
    ⦃⌜True⌝⦄ json.scalar.parse_duration_frac l
    ⦃⇓ r => ⌜Parsed (fun n : Std.I64 => Tail l.val n.val) r⌝⦄ := by
  unfold json.scalar.parse_duration_frac
  refine cut (fun b => b = true ↔ l.val = []) (by mvcgen; simp) fun b empty => ?_
  refine arms (fun h => total_iff.mpr fun _ => ⟨_, rfl, .value (.inl ⟨empty.mp h, rfl⟩)⟩) fun h => ?_
  have some' : l.val ≠ [] := fun e => h (empty.mpr e)
  have long := List.length_pos_iff.mpr some'
  refine cut _ (total_iff.mpr fun _ => total (split_at_spec l ⟨1, by decide⟩) (by simp; omega)) fun a ha => ?_
  have seg : a.2.val = l.val.tail := by rw [ha.2]; simp
  refine cut _ (nanos_exact a.2) fun r post => ?_
  rw [seg] at post
  cases r with
  | none => refuse fun ⟨_, h⟩ => h.elim (fun e => some' e.1) fun e => post.2 rfl ⟨_, e.2⟩
  | some v => exact total_iff.mpr fun _ => ⟨_, rfl, .value (.inr ⟨some', post.1 v rfl⟩)⟩

theorem Tail.small {l n} (h : Tail l n) : 0 ≤ n ∧ n < 10 ^ 9 := by
  rcases h with ⟨_, rfl⟩ | ⟨_, _, few, all, rfl⟩
  · decide
  have one := Nat.mul_lt_mul_of_pos_right (number_lt all) (Nat.pow_pos (n := 9 - l.tail.length) (show 0 < 10 by decide))
  rw [← Nat.pow_add, show l.tail.length + (9 - l.tail.length) = 9 from by omega] at one
  omega

set_option hygiene false in
/-- Everything between the sign and the last test of it. -/
macro "duration_steps" : tactic => `(tactic| (
  rw [bind_ok]
  refine cut _ (total_iff.mpr fun _ => total (sub_spec raw.len ⟨1, by decide⟩) (by simp <;> omega)) fun stop hs => ?_
  have hs : stop.val = raw.val.length - 1 := by simpa using hs
  refine cut _ (total_iff.mpr fun _ => total (split_at_spec raw stop) (by omega)) fun body hbody => ?_
  have bodyIs : body.1.val = raw.val.dropLast := by rw [hbody.1, hs, List.dropLast_eq_take]
  refine cut _ (total_iff.mpr fun _ => total (split_at_spec body.1 _) (by rw [bodyIs]; simp <;> omega)) fun rest hrest => ?_
  have restIs : rest.2.val = spanOf raw.val := by rw [hrest.2, bodyIs]; exact startIs
  have restShort : rest.2.val.length ≤ raw.val.length := by rw [hrest.2, bodyIs]; simp <;> omega
  refine cut _ (dot_exact rest.2 (by unfold Short; omega)) fun dot hdot => ?_
  have split := wholeOf_append rest.2.val
  have inside : dot.val ≤ rest.2.val.length := by
    have := congrArg List.length split
    rw [List.length_append] at this
    omega
  refine cut _ (total_iff.mpr fun _ => total (split_at_spec rest.2 dot) inside) fun parts hparts => ?_
  have wholeIs : parts.1.val = wholeOf (spanOf raw.val) := by
    rw [hparts.1, hdot, ← restIs]
    conv => lhs; arg 2; rw [← split]
    simp
  have pointIs : parts.2.val = pointOf (spanOf raw.val) := by
    rw [hparts.2, hdot, ← restIs]
    conv => lhs; arg 2; rw [← split]
    simp
  have partsLen : parts.1.len.val = (wholeOf (spanOf raw.val)).length := by rw [← wholeIs]; simp
  refine cut _ (tail_exact parts.2) fun r hr => ?_
  rw [pointIs] at hr
  cases hr
  case malformed none =>
    refuse fun ⟨⟨_, w⟩, _, _, _, s, n, _, _, t, _⟩ => none ⟨⟨n, by have := t.small; omega⟩, t⟩
  rename_i ns hn
  have near := hn.small
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  refine arms (fun h => ?_) fun few => ?_
  · refuse fun ⟨_, _, _, h', _⟩ => by have : 12 < parts.1.len.val := h; omega
  have few : (wholeOf (spanOf raw.val)).length ≤ 12 := by have : ¬ 12 < parts.1.len.val := few; omega
  refine cut _ (total_iff.mpr fun _ => total (digits_i64_exact parts.1) (by rw [wholeIs]; omega)) fun o value => ?_
  rw [wholeIs] at value
  cases o
  case none => refuse fun ⟨_, _, _, _, _, _, d, _⟩ => value.2 rfl ⟨d.1, d.2.1⟩
  rename_i secs
  have positive := (value.1 _ rfl).2.2
  refine arms (fun h => ?_) fun cap => ?_
  · refuse fun ⟨_, _, _, _, s, _, d, le, _⟩ => by
      have : 315576000000 < secs.val := h
      have := d.2.2
      omega
  have cap : secs.val ≤ 315576000000 := by have : ¬ 315576000000 < secs.val := cap; omega))

theorem duration_exact (raw : Slice Std.U8) :
    ⦃⌜raw.val.length < 2 ^ 40⌝⦄ json.scalar.parse_duration raw
    ⦃⇓ r => ⌜Parsed (fun p : Std.I64 × Std.I64 => Duration raw.val p.1.val p.2.val) r⌝⦄ := by
  refine total_iff.mpr fun small => total (P := True) ?_ trivial
  have size := usize_size
  have len : raw.len.val = raw.val.length := by simp
  have half := i64_half
  unfold json.scalar.parse_duration
  refine arms (fun h => ?_) fun long => ?_
  · refuse fun ⟨_, h', _⟩ => by have : raw.len.val < 2 := h; omega
  have long : 2 ≤ raw.val.length := by have : ¬ raw.len.val < 2 := long; omega
  dsimp only
  refine cut _ (total_iff.mpr fun _ => total (sub_spec raw.len ⟨1, by decide⟩) (by simp <;> omega)) fun last hl => ?_
  have hl : last.val = raw.val.length - 1 := by simpa using hl
  refine cut _ (total_iff.mpr fun _ => total (slice_index_spec raw last) (by omega)) fun x hx => ?_
  rw [hl] at hx
  refine arms (fun h => ?_) fun ends => ?_
  · refuse fun ⟨_, _, h', _⟩ => bne_iff_ne.mp h (UScalar.val_inj ((at_iff hx _).mp h'))
  have ends : At raw.val (raw.val.length - 1) 115 := ⟨x, hx, congrArg UScalar.val (by simpa using ends)⟩
  refine cut _ (total_iff.mpr fun _ => total (slice_index_spec raw ⟨0, by decide⟩) (by simp <;> omega)) fun first hf => ?_
  refine arms (fun minus => ?_) fun plus => ?_
  · have minus : At raw.val 0 45 := ⟨first, hf, congrArg UScalar.val minus⟩
    have startIs : raw.val.dropLast.drop 1 = spanOf raw.val := by
      obtain ⟨y, hy, value⟩ := minus
      have : raw.val.dropLast[0]? = some y := by
        rw [List.dropLast_eq_take, List.getElem?_take_of_lt (by omega)]; exact hy
      exact (past_yes (i := 0) this (by simp [value])).symm
    duration_steps
    refine arms (fun _ => ?_) fun h => absurd (UScalar.val_inj ((at_iff hf _).mp minus)) h
    refine cut _ (total_iff.mpr fun _ => total (isub_spec _ secs) (by dsimp only; omega)) fun a ha => ?_
    refine cut _ (total_iff.mpr fun _ => total (isub_spec _ ns) (by dsimp only; omega)) fun b hb => ?_
    dsimp only at ha hb
    exact total_iff.mpr fun _ => ⟨_, rfl, .value ⟨long, ends, few, _, _, value.1 _ rfl, cap, hn,
      .inl ⟨minus, by dsimp only; omega, by dsimp only; omega⟩⟩⟩
  · have plus : ¬ At raw.val 0 45 := fun h => plus (UScalar.val_inj ((at_iff hf _).mp h))
    have startIs : raw.val.dropLast.drop 0 = spanOf raw.val := by
      have : raw.val.dropLast[0]? = some first := by
        rw [List.dropLast_eq_take, List.getElem?_take_of_lt (by omega)]; exact hf
      exact (past_no (i := 0) this (by simpa using fun e => plus ⟨first, hf, e⟩)).symm
    duration_steps
    refine arms (fun h => absurd ⟨_, hf, congrArg UScalar.val h⟩ plus) fun _ => ?_
    exact total_iff.mpr fun _ => ⟨_, rfl, .value ⟨long, ends, few, _, _, value.1 _ rfl, cap, hn,
      .inr ⟨plus, rfl, rfl⟩⟩⟩

end AuthzProof.JsonClock
