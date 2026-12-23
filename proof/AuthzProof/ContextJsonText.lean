module
public import AuthzProof.ContextJsonCalendar
public import AuthzProof.ContextJsonSpelled
public import AuthzProof.ContextProtoWriter
public import AuthzProof.Time

/-! What the ProtoJSON encoder writes for integers and instants (§4.4). -/

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
set_option linter.deprecated.syntax false
set_option autoImplicit false

namespace AuthzProof.ContextJson
open Triple
open ContextProto (Adds Out bind_ok_iff extend_adds)
open JsonDecimal (number)
open JsonClock (Civil Clock part beforeYear beforeMonth monthDays civilSeconds Timestamp Zone Subsecond Nanos)

theorem push_adds (b : Std.U8) : Adds (fun out => alloc.vec.Vec.push out b) [b] := fun out r => by
  change alloc.vec.Vec.push out b = .ok r ↔ _
  constructor
  · intro h
    have room : out.val.length + 1 < UScalarTy.Usize.size := Nat.lt_of_not_le fun full => by
      rw [(alloc.vec.Vec.push_eq_fail_iff (e := .maximumSizeExceeded)).mpr ⟨full, rfl⟩] at h; cases h
    rw [alloc.vec.Vec.push_of_lt out b room] at h
    cases h; rfl
  · intro h
    have room : out.val.length + 1 < UScalarTy.Usize.size := by have := r.bound; rw [h] at this; simpa using this
    rw [alloc.vec.Vec.push_of_lt out b room]
    exact congrArg _ (Slice.val_inj h.symm)

/-- The decimal digit of a number's last place. -/
def dig (n : Nat) : Std.U8 := ⟨48 + n % 10, Nat.lt_of_lt_of_le (show 48 + n % 10 < 58 by omega) (by decide)⟩

theorem dig_val (n : Nat) : (dig n).val = 48 + n % 10 := rfl

/-! ## Division on numbers that are not negative -/

private theorem half : IScalarTy.I64.half = 9223372036854775808 := by decide

theorem quotient {a b : Std.I64} (m n : Nat) (ha : a.val = m) (hb : b.val = n) (pos : 0 < n) :
    ∃ q : Std.I64, a / b = Result.ok q ∧ q.val = (m / n : Nat) := by
  obtain ⟨q, run, _, e⟩ := total (JsonDigits.idiv_spec a b) (by omega)
  exact ⟨q, run, by rw [e (by omega), ha, hb]; rfl⟩

theorem rest {a b : Std.I64} (m n : Nat) (ha : a.val = m) (hb : b.val = n) (pos : 0 < n) :
    ∃ q : Std.I64, a % b = Result.ok q ∧ q.val = (m % n : Nat) := by
  obtain ⟨q, run, e⟩ := total (JsonDigits.imod_spec a b) (by omega)
  exact ⟨q, run, by rw [e, ha, hb]; rfl⟩

theorem sum {a b : Std.I64} (m : Nat) (h : a.val + b.val = m) (few : m < 2 ^ 62) : ∃ q : Std.I64, a + b = Result.ok q ∧ q.val = m := by
  obtain ⟨q, run, e⟩ := total (JsonDigits.iadd_spec a b) (by rw [half]; omega)
  exact ⟨q, run, e.trans h⟩

theorem difference {a b : Std.I64} (m : Nat) (h : a.val - b.val = m) (few : m < 2 ^ 62) : ∃ q : Std.I64, a - b = Result.ok q ∧ q.val = m := by
  obtain ⟨q, run, e⟩ := total (JsonDigits.isub_spec a b) (by rw [half]; omega)
  exact ⟨q, run, e.trans h⟩

theorem product {a b : Std.I64} (m n : Nat) (ha : a.val = m) (hb : b.val = n) (few : m * n < 2 ^ 62) :
    ∃ q : Std.I64, a * b = Result.ok q ∧ q.val = (m * n : Nat) := by
  have same : a.val * b.val = (m * n : Nat) := by rw [ha, hb]; rfl
  obtain ⟨q, run, e⟩ := total (JsonDigits.imul_spec a b) (by rw [half, same]; omega)
  exact ⟨q, run, e.trans same⟩

/-! ## Digits -/

theorem digit_adds {v : Std.I64} (n : Nat) (h : v.val = n) : Adds (fun out => context.codec.push_digit out v) [dig n] := by
  obtain ⟨r, run, e⟩ := rest (b := ⟨10, by decide⟩) n 10 h rfl (by decide)
  have u8 : UScalarTy.U8.size = 256 := by decide
  have small : (IScalar.hcast .U8 r).val = n % 10 := by
    have := IScalar.hcast_val r .U8
    rw [u8, e] at this; omega
  have digit : (⟨48, by decide⟩ : Std.U8) + IScalar.hcast .U8 r = Result.ok (dig n) :=
    UScalar.add_eq_ok_iff.mpr (by rw [small]; rfl)
  intro out r'
  simp only [context.codec.push_digit, run, bind_ok, lift, digit]
  exact push_adds _ out r'

def two (n : Nat) : Bytes := [dig (n / 10), dig (n % 10)]
def four (n : Nat) : Bytes := [dig (n / 1000), dig (n / 100 % 10), dig (n / 10 % 10), dig (n % 10)]
def three (n : Nat) : Bytes := [dig (n / 100), dig (n / 10 % 10), dig (n % 10)]

theorem two_adds {v : Std.I64} (n : Nat) (h : v.val = n) : Adds (fun out => context.codec.push_two_digits out v) (two n) := by
  obtain ⟨a, r1, e1⟩ := quotient (b := ⟨10, by decide⟩) n 10 h rfl (by decide)
  obtain ⟨b, r2, e2⟩ := rest (b := ⟨10, by decide⟩) n 10 h rfl (by decide)
  simp only [context.codec.push_two_digits, r1, r2, bind_ok]
  exact (digit_adds _ e1).seq (digit_adds _ e2)

theorem four_adds {v : Std.I64} (n : Nat) (h : v.val = n) : Adds (fun out => context.codec.push_four_digits out v) (four n) := by
  obtain ⟨a, r1, e1⟩ := quotient (b := ⟨1000, by decide⟩) n 1000 h rfl (by decide)
  obtain ⟨b, r2, e2⟩ := quotient (b := ⟨100, by decide⟩) n 100 h rfl (by decide)
  obtain ⟨c, r3, e3⟩ := rest (b := ⟨10, by decide⟩) _ 10 e2 rfl (by decide)
  obtain ⟨d, r4, e4⟩ := quotient (b := ⟨10, by decide⟩) n 10 h rfl (by decide)
  obtain ⟨e, r5, e5⟩ := rest (b := ⟨10, by decide⟩) _ 10 e4 rfl (by decide)
  obtain ⟨f, r6, e6⟩ := rest (b := ⟨10, by decide⟩) n 10 h rfl (by decide)
  simp only [context.codec.push_four_digits, r1, r2, r3, r4, r5, r6, bind_ok]
  exact (digit_adds _ e1).seq ((digit_adds _ e3).seq ((digit_adds _ e5).seq (digit_adds _ e6)))

theorem three_adds (v : Std.U32) (small : v.val < 1000) : Adds (fun out => context.codec.push_three_digits out v) (three v.val) := by
  have u8 : UScalarTy.U8.size = 256 := by decide
  have u32 : UScalarTy.U32.size = 4294967296 := by decide
  have divide : ∀ (a b : Std.U32), b.val ≠ 0 → ∃ q : Std.U32, a / b = Result.ok q ∧ q.val = a.val / b.val := fun a b h =>
    ⟨⟨a.val / b.val, Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.bound⟩, UScalar.div_eq_ok_iff.mpr ⟨h, rfl⟩, rfl⟩
  have leave : ∀ (a b : Std.U32), b.val ≠ 0 → ∃ q : Std.U32, a % b = Result.ok q ∧ q.val = a.val % b.val := fun a b h =>
    ⟨⟨a.val % b.val, Nat.lt_of_le_of_lt (Nat.mod_le _ _) a.bound⟩, UScalar.mod_eq_ok_iff.mpr ⟨h, rfl⟩, rfl⟩
  have digit : ∀ (a : Std.U32) (n : Nat), a.val = n → n < 10 → (⟨48, by decide⟩ : Std.U8) + UScalar.cast .U8 a = Result.ok (dig n) := fun a n h less =>
    UScalar.add_eq_ok_iff.mpr (by rw [UScalar.cast_val_of_lt a (by omega), h, dig_val]; change 48 + n % 10 = 48 + n; omega)
  obtain ⟨a, r1, e1⟩ := divide v ⟨100, by decide⟩ (by decide)
  obtain ⟨b, r2, e2⟩ := divide v ⟨10, by decide⟩ (by decide)
  obtain ⟨c, r3, e3⟩ := leave b ⟨10, by decide⟩ (by decide)
  obtain ⟨d, r4, e4⟩ := leave v ⟨10, by decide⟩ (by decide)
  change a.val = v.val / 100 at e1; change b.val = v.val / 10 at e2; change c.val = b.val % 10 at e3; change d.val = v.val % 10 at e4
  rw [e2] at e3
  simp only [context.codec.push_three_digits, r1, r2, r3, r4, bind_ok, lift, digit _ _ e1 (by omega), digit _ _ e3 (by omega), digit _ _ e4 (by omega)]
  exact (push_adds _).seq ((push_adds _).seq (push_adds _))

/-! ## Reading digits back -/

theorem dig_digit (n : Nat) : JsonRules.Digit (dig n) := ⟨by rw [dig_val]; omega, by rw [dig_val]; omega⟩

theorem two_digits (n : Nat) : JsonDigits.Digits (two n) := by
  simp only [two, JsonDigits.Digits, List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl) <;> exact dig_digit _
theorem four_digits (n : Nat) : JsonDigits.Digits (four n) := by
  simp only [four, JsonDigits.Digits, List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl | rfl | rfl) <;> exact dig_digit _
theorem three_digits (n : Nat) : JsonDigits.Digits (three n) := by
  simp only [three, JsonDigits.Digits, List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl | rfl) <;> exact dig_digit _

theorem two_number {n : Nat} (h : n < 100) : number (two n) = n := by
  simp only [two, number, List.foldl, dig_val]; omega
theorem four_number {n : Nat} (h : n < 10000) : number (four n) = n := by
  simp only [four, number, List.foldl, dig_val]; omega

/-- The fraction of a second in as many places as it needs: none, three, six or nine. -/
def fraction (n : Nat) : Bytes :=
  if n = 0 then [] else (⟨46, by decide⟩ : Std.U8) :: (three (n / 1000000) ++
    if n % 1000000 = 0 then [] else three (n / 1000 % 1000) ++ if n % 1000 = 0 then [] else three (n % 1000))

private theorem run_digits (ds : Bytes) (h : JsonDigits.Digits ds) :
    JsonDecimal.run (ds ++ [⟨90, by decide⟩]) = ds ∧ JsonRules.digits (ds ++ [⟨90, by decide⟩]) = [⟨90, by decide⟩] := by
  induction ds with
  | nil => exact ⟨by decide, by decide⟩
  | cons d ds ih =>
    obtain ⟨a, b⟩ := ih fun x m => h x (by simp [m])
    have : JsonRules.Digit d := h d (by simp)
    exact ⟨by rw [JsonDecimal.run] at a ⊢; simp only [List.cons_append, List.takeWhile_cons, this, decide_true, ↓reduceIte, a],
      by rw [JsonRules.digits] at b ⊢; simp only [List.cons_append, List.dropWhile_cons, this, decide_true, ↓reduceIte, b]⟩

theorem fraction_nanos {n : Nat} (some_ : n ≠ 0) (few : n < 1000000000) :
    ∃ ds, fraction n = (⟨46, by decide⟩ : Std.U8) :: ds ∧ JsonDigits.Digits ds ∧ Nanos ds n := by
  unfold fraction
  rw [ite_eq_right some_]
  refine ⟨_, rfl, ?_⟩
  by_cases a : n % 1000000 = 0
  · rw [ite_eq_left a, List.append_nil]
    refine ⟨three_digits _, by simp [three], by simp [three], three_digits _, ?_⟩
    simp only [three, number, List.foldl, dig_val, List.length_cons, List.length_nil]; omega
  rw [ite_eq_right a]
  have joined : ∀ {a b : Bytes}, JsonDigits.Digits a → JsonDigits.Digits b → JsonDigits.Digits (a ++ b) := fun x y b m =>
    (List.mem_append.mp m).elim (x b) (y b)
  by_cases b : n % 1000 = 0
  · rw [ite_eq_left b, List.append_nil]
    have d := joined (three_digits (n / 1000000)) (three_digits (n / 1000 % 1000))
    refine ⟨d, by simp [three], by simp [three], d, ?_⟩
    simp only [three, number, List.cons_append, List.nil_append, List.foldl, dig_val, List.length_cons, List.length_nil]; omega
  · rw [ite_eq_right b]
    have d := joined (three_digits (n / 1000000)) (joined (three_digits (n / 1000 % 1000)) (three_digits (n % 1000)))
    refine ⟨d, by simp [three], by simp [three], d, ?_⟩
    simp only [three, number, List.cons_append, List.nil_append, List.foldl, dig_val, List.length_cons, List.length_nil]; omega

/-! ## Instants -/

def stamp (y m d h n s ns : Nat) : Bytes :=
  four y ++ ([⟨45, by decide⟩] ++ (two m ++ ([⟨45, by decide⟩] ++ (two d ++ ([⟨84, by decide⟩] ++ (two h ++ ([⟨58, by decide⟩] ++
    (two n ++ ([⟨58, by decide⟩] ++ (two s ++ (fraction ns ++ [⟨90, by decide⟩])))))))))))

/-- A date and time so written is read as the same instant. -/
theorem stamp_reads {y m d h n s ns : Nat} {secs : Int} (hy : 1 ≤ y ∧ y ≤ 9999) (hm : 1 ≤ m ∧ m ≤ 12) (hd : 1 ≤ d ∧ d ≤ monthDays y m)
    (hh : h ≤ 23) (hn : n ≤ 59) (hs : s ≤ 59) (few : ns < 1000000000)
    (same : secs = ((beforeYear y : Int) - beforeYear 1970 + beforeMonth y m + d - 1) * 86400 + h * 3600 + n * 60 + s)
    (low : -62135596800 ≤ secs) (high : secs ≤ 253402300799) : Timestamp (stamp y m d h n s ns) secs ns := by
  have month : monthDays y m ≤ 31 := by unfold monthDays; (repeat' split) <;> omega
  have p0 : number (part (stamp y m d h n s ns) 0 4) = y := four_number (by omega)
  have p5 : number (part (stamp y m d h n s ns) 5 2) = m := two_number (by omega)
  have p8 : number (part (stamp y m d h n s ns) 8 2) = d := two_number (by omega)
  have p11 : number (part (stamp y m d h n s ns) 11 2) = h := two_number (by omega)
  have p14 : number (part (stamp y m d h n s ns) 14 2) = n := two_number (by omega)
  have p17 : number (part (stamp y m d h n s ns) 17 2) = s := two_number (by omega)
  have tail : (stamp y m d h n s ns).drop 19 = fraction ns ++ [⟨90, by decide⟩] := rfl
  have civil : Civil (stamp y m d h n s ns) := by
    refine ⟨by simp [stamp, four, two], ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩,
      ⟨four_digits _, two_digits _, two_digits _⟩, ?_, ?_, ?_, ⟨two_digits _, by rw [p11]; exact hh⟩, ⟨two_digits _, by rw [p14]; exact hn⟩, ⟨two_digits _, by rw [p17]; exact hs⟩⟩
    · rw [JsonClock.yearOf, p0]; omega
    · rw [JsonClock.monthOf, p5]; exact hm
    · rw [JsonClock.dayOf, JsonClock.yearOf, JsonClock.monthOf, p8, p0, p5]; exact hd
  have seconds : civilSeconds (stamp y m d h n s ns) = secs := by
    rw [JsonClock.civil_sum, JsonClock.yearOf, JsonClock.monthOf, JsonClock.dayOf, p0, p5, p8, p11, p14, p17, same]
  have utc : Zone [(⟨90, by decide⟩ : Std.U8)] 0 := .utc rfl ⟨_, rfl, rfl⟩
  refine ⟨civil, [⟨90, by decide⟩], 0, ?_, utc, by rw [seconds]; omega, low, high⟩
  rcases Nat.eq_zero_or_pos ns with z | pos
  · subst z
    exact .none (raw := stamp y m d h n s 0) fun ⟨b, at_, e⟩ => by cases at_; cases e
  · obtain ⟨ds, form, digits, nanos⟩ := fraction_nanos (n := ns) (by omega) few
    obtain ⟨r1, r2⟩ := run_digits ds digits
    have after : (stamp y m d h n s ns).drop 20 = ds ++ [⟨90, by decide⟩] := by
      rw [show (stamp y m d h n s ns).drop 20 = ((stamp y m d h n s ns).drop 19).drop 1 by rw [List.drop_drop], tail, form]; rfl
    have point : JsonClock.At (stamp y m d h n s ns) 19 46 := by
      refine ⟨⟨46, by decide⟩, ?_, rfl⟩
      have := congrArg (·[0]?) tail
      simp only [List.getElem?_drop, form] at this
      exact this
    have := Subsecond.digits (raw := stamp y m d h n s ns) point (by rw [after, r1]; exact nanos)
    rw [after, r2] at this
    exact this

private theorem fraction_adds (v : Std.U32) (few : v.val < 1000000000) : Adds (fun out => do
    let last ←
      if v != (⟨0, by decide⟩ : Std.U32) then do
        let a ← alloc.vec.Vec.push out (⟨46, by decide⟩ : Std.U8)
        let i ← v / (⟨1000000, by decide⟩ : Std.U32)
        let b ← context.codec.push_three_digits a i
        let j ← v % (⟨1000000, by decide⟩ : Std.U32)
        if j != (⟨0, by decide⟩ : Std.U32) then
          let k ← v / (⟨1000, by decide⟩ : Std.U32)
          let l ← k % (⟨1000, by decide⟩ : Std.U32)
          let c ← context.codec.push_three_digits b l
          let m ← v % (⟨1000, by decide⟩ : Std.U32)
          if m != (⟨0, by decide⟩ : Std.U32) then context.codec.push_three_digits c m else .ok c
        else .ok b
      else .ok out
    alloc.vec.Vec.push last (⟨90, by decide⟩ : Std.U8)) (fraction v.val ++ [⟨90, by decide⟩]) := by
  have u32 : UScalarTy.U32.size = 4294967296 := by decide
  have divide : ∀ (a b : Std.U32), b.val ≠ 0 → ∃ q : Std.U32, a / b = Result.ok q ∧ q.val = a.val / b.val := fun a b h =>
    ⟨⟨a.val / b.val, Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.bound⟩, UScalar.div_eq_ok_iff.mpr ⟨h, rfl⟩, rfl⟩
  have leave : ∀ (a b : Std.U32), b.val ≠ 0 → ∃ q : Std.U32, a % b = Result.ok q ∧ q.val = a.val % b.val := fun a b h =>
    ⟨⟨a.val % b.val, Nat.lt_of_le_of_lt (Nat.mod_le _ _) a.bound⟩, UScalar.mod_eq_ok_iff.mpr ⟨h, rfl⟩, rfl⟩
  have zero : ∀ a : Std.U32, (a != (⟨0, by decide⟩ : Std.U32)) = decide (a.val ≠ 0) := fun a => by
    by_cases h : a = (⟨0, by decide⟩ : Std.U32)
    · subst h; rfl
    · rw [bne_iff_ne.mpr h, decide_eq_true (show a.val ≠ 0 from fun e => h (UScalar.val_inj e))]
  obtain ⟨i, r1, e1⟩ := divide v ⟨1000000, by decide⟩ (by decide)
  obtain ⟨j, r2, e2⟩ := leave v ⟨1000000, by decide⟩ (by decide)
  obtain ⟨k, r3, e3⟩ := divide v ⟨1000, by decide⟩ (by decide)
  obtain ⟨l, r4, e4⟩ := leave k ⟨1000, by decide⟩ (by decide)
  obtain ⟨m, r5, e5⟩ := leave v ⟨1000, by decide⟩ (by decide)
  change i.val = v.val / 1000000 at e1; change j.val = v.val % 1000000 at e2; change k.val = v.val / 1000 at e3
  change l.val = k.val % 1000 at e4; change m.val = v.val % 1000 at e5
  rw [e3] at e4
  simp only [r1, r2, r3, r4, r5, bind_ok, zero, decide_eq_true_eq, e2, e5]
  unfold fraction
  by_cases a : v.val = 0
  · simp only [a, ne_eq, not_true_eq_false, ↓reduceIte]; exact push_adds _
  simp only [a, ne_eq, not_false_eq_true, ↓reduceIte]
  refine (push_adds _).seq ?_
  rw [← e1]
  by_cases b : v.val % 1000000 = 0
  · simp only [b, not_true_eq_false, ↓reduceIte]
    exact (three_adds i (by omega)).seq (push_adds _)
  simp only [b, not_false_eq_true, ↓reduceIte]
  refine (three_adds i (by omega)).seq ?_
  rw [← e4]
  by_cases c : v.val % 1000 = 0
  · simp only [c, not_true_eq_false, ↓reduceIte]
    exact (three_adds l (by omega)).seq (push_adds _)
  simp only [c, not_false_eq_true, ↓reduceIte]
  rw [← e5]
  exact (three_adds l (by omega)).seq ((three_adds m (by omega)).seq (push_adds _))

private theorem pull {α β : Type} {c : Prop} [Decidable c] {a b : Aeneas.Bounded.Result α} {x : α} (h : (if c then a else b) = .ok x)
    (k : α → Aeneas.Bounded.Result β) : (if c then a >>= k else b >>= k) = k x := by
  by_cases g : c
  · rw [ite_eq_left g] at h ⊢; rw [h, bind_ok]
  · rw [ite_eq_right g] at h ⊢; rw [h, bind_ok]

private theorem pull₂ {α β γ : Type} {c : Prop} [Decidable c] {a : Aeneas.Bounded.Result α} {d : Aeneas.Bounded.Result γ} {b : γ → Aeneas.Bounded.Result α} {x : α}
    (h : (if c then a else d >>= b) = .ok x) (k : α → Aeneas.Bounded.Result β) :
    (if c then a >>= k else d >>= fun i => b i >>= k) = k x := by
  rw [← pull h k]; congr 1; exact (bind_assoc _ _ _).symm

theorem stamp_ascii (y m d h n s ns : Nat) : ∀ b ∈ stamp y m d h n s ns, b.val < 128 := by
  have digit : ∀ {l : Bytes}, JsonDigits.Digits l → ∀ b ∈ l, b.val < 128 := fun x b m => by have := (x b m).2; omega
  have cut : ∀ b ∈ fraction ns, b.val < 128 := by
    unfold fraction
    intro b m
    repeat' split at m
    all_goals simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at m
    · rcases m with rfl | m
      · decide
      · exact digit (three_digits _) b m
    · rcases m with rfl | m | m
      · decide
      · exact digit (three_digits _) b m
      · exact digit (three_digits _) b m
    · rcases m with rfl | m | m | m
      · decide
      · exact digit (three_digits _) b m
      · exact digit (three_digits _) b m
      · exact digit (three_digits _) b m
  intro b m
  simp only [stamp, List.mem_append, List.mem_singleton] at m
  rcases m with m | rfl | m | rfl | m | rfl | m | rfl | m | rfl | m | m | rfl
  · exact digit (four_digits _) b m
  · decide
  · exact digit (two_digits _) b m
  · decide
  · exact digit (two_digits _) b m
  · decide
  · exact digit (two_digits _) b m
  · decide
  · exact digit (two_digits _) b m
  · decide
  · exact digit (two_digits _) b m
  · exact cut b m
  · decide

/-- Every instant a timestamp can hold is written, and read back as itself. -/
theorem format_total (t : freshness.Timestamp) (valid : Time.Valid t) :
    ∃ out, context.codec.format_ts t = .ok out ∧ Timestamp out.val t.seconds.val t.nanos.val ∧ ∀ b ∈ out.val, b.val < 128 := by
  obtain ⟨low, high, _, few⟩ := valid
  have day : ∃ days : Std.I64, (if t.seconds >= (⟨0, by decide⟩ : Std.I64) then t.seconds / (⟨86400, by decide⟩ : Std.I64) else do
      let i ← t.seconds - (⟨86399, by decide⟩ : Std.I64)
      i / (⟨86400, by decide⟩ : Std.I64) : Aeneas.Bounded.Result Std.I64) = .ok days ∧ days.val = t.seconds.val / 86400 := by
    by_cases h : t.seconds >= (⟨0, by decide⟩ : Std.I64)
    · have h' : 0 ≤ t.seconds.val := h
      rw [ite_eq_left h]
      obtain ⟨q, run, _, e⟩ := total (JsonDigits.idiv_spec t.seconds ⟨86400, by decide⟩) (by decide)
      exact ⟨q, run, e h'⟩
    · have h' : ¬ 0 ≤ t.seconds.val := h
      rw [ite_eq_right h]
      obtain ⟨p, run, e⟩ := total (JsonDigits.isub_spec t.seconds ⟨86399, by decide⟩) (by have := half; dsimp only; omega)
      obtain ⟨q, run', e', _⟩ := total (JsonDigits.idiv_spec p ⟨86400, by decide⟩) (by decide)
      refine ⟨q, by rw [run, bind_ok, run'], ?_⟩
      dsimp only at e e'
      rw [e', Int.tdiv_eq_ediv, e]
      have : Int.sign 86400 = 1 := rfl
      split <;> omega
  obtain ⟨days, r1, e1⟩ := day
  obtain ⟨z, hz⟩ : ∃ z : Nat, days.val + 719468 = z := ⟨(days.val + 719468).toNat, by omega⟩
  obtain ⟨r, hr⟩ : ∃ r : Nat, t.seconds.val % 86400 = r := ⟨(t.seconds.val % 86400).toNat, by omega⟩
  have after : 306 ≤ z := by omega
  have before : z < 4000000 := by omega
  obtain ⟨i, r2, e2⟩ := total (JsonDigits.imul_spec days ⟨86400, by decide⟩) (by have := half; dsimp only; omega)
  dsimp only at e2
  obtain ⟨rem, r3, e3⟩ := difference (a := t.seconds) (b := i) r (by omega) (by omega)
  obtain ⟨hour, r4, e4⟩ := quotient (b := ⟨3600, by decide⟩) r 3600 e3 rfl (by decide)
  obtain ⟨i1, r5, e5⟩ := quotient (b := ⟨60, by decide⟩) r 60 e3 rfl (by decide)
  obtain ⟨minute, r6, e6⟩ := rest (b := ⟨60, by decide⟩) _ 60 e5 rfl (by decide)
  obtain ⟨second, r7, e7⟩ := rest (b := ⟨60, by decide⟩) r 60 e3 rfl (by decide)
  obtain ⟨zz, r8, e8⟩ := sum (a := days) (b := ⟨719468, by decide⟩) z hz (by omega)
  have positive : zz >= (⟨0, by decide⟩ : Std.I64) := by change 0 ≤ zz.val; omega
  obtain ⟨era, r9, e9⟩ := quotient (b := ⟨146097, by decide⟩) z 146097 e8 rfl (by decide)
  obtain ⟨i2, r10, e10⟩ := product (b := ⟨146097, by decide⟩) (z / 146097) 146097 e9 rfl (by omega)
  have cycle := Nat.div_add_mod z 146097
  obtain ⟨doe, r11, e11⟩ := difference (a := zz) (b := i2) (z % 146097) (by omega) (by omega)
  have doeLow : z % 146097 < 146097 := Nat.mod_lt _ (by decide)
  obtain ⟨era', hera⟩ : ∃ e, e = z / 146097 := ⟨_, rfl⟩
  obtain ⟨doe', hdoe⟩ : ∃ e, e = z % 146097 := ⟨_, rfl⟩
  have eraLow : era' ≤ 27 := by omega
  rw [← hera] at e9 cycle; rw [← hdoe] at e11 doeLow cycle
  obtain ⟨i3, r12, e12⟩ := quotient (b := ⟨1460, by decide⟩) doe' 1460 e11 rfl (by decide)
  obtain ⟨i4, r13, e13⟩ := difference (a := doe) (b := i3) (doe' - doe' / 1460) (by omega) (by omega)
  obtain ⟨i5, r14, e14⟩ := quotient (b := ⟨36524, by decide⟩) doe' 36524 e11 rfl (by decide)
  obtain ⟨i6, r15, e15⟩ := sum (a := i4) (b := i5) (doe' - doe' / 1460 + doe' / 36524) (by omega) (by omega)
  obtain ⟨i7, r16, e16⟩ := quotient (b := ⟨146096, by decide⟩) doe' 146096 e11 rfl (by decide)
  obtain ⟨i8, r17, e17⟩ := difference (a := i6) (b := i7) (evened doe') (by unfold evened; omega) (by unfold evened; omega)
  obtain ⟨yoe, r18, e18⟩ := quotient (b := ⟨365, by decide⟩) (evened doe') 365 e17 rfl (by decide)
  obtain ⟨yoe', hyoe⟩ : ∃ e, e = evened doe' / 365 := ⟨_, rfl⟩
  rw [← hyoe] at e18
  obtain ⟨top, starts, ends, _⟩ := cycle_year doeLow hyoe
  obtain ⟨i9, r19, e19⟩ := product (a := ⟨365, by decide⟩) (b := yoe) 365 yoe' rfl e18 (by omega)
  obtain ⟨i10, r20, e20⟩ := quotient (b := ⟨4, by decide⟩) yoe' 4 e18 rfl (by decide)
  obtain ⟨i11, r21, e21⟩ := sum (a := i9) (b := i10) (365 * yoe' + yoe' / 4) (by omega) (by omega)
  obtain ⟨i12, r22, e22⟩ := quotient (b := ⟨100, by decide⟩) yoe' 100 e18 rfl (by decide)
  obtain ⟨i13, r23, e23⟩ := difference (a := i11) (b := i12) (opens yoe') (by unfold opens; omega) (by omega)
  obtain ⟨doy', hdoy⟩ : ∃ e, e = doe' - opens yoe' := ⟨_, rfl⟩
  obtain ⟨doy, r24, e24⟩ := difference (a := doe) (b := i13) doy' (by omega) (by omega)
  have doyLow : doy' < 366 := by omega
  obtain ⟨eleven, room⟩ := year_month doy' doyLow
  obtain ⟨i14, r25, e25⟩ := product (a := ⟨5, by decide⟩) (b := doy) 5 doy' rfl e24 (by omega)
  obtain ⟨i15, r26, e26⟩ := sum (a := i14) (b := ⟨2, by decide⟩) (5 * doy' + 2) (by dsimp only; omega) (by omega)
  obtain ⟨mp, r27, e27⟩ := quotient (b := ⟨153, by decide⟩) (5 * doy' + 2) 153 e26 rfl (by decide)
  obtain ⟨mp', hmp⟩ : ∃ e, e = (5 * doy' + 2) / 153 := ⟨_, rfl⟩
  rw [← hmp] at e27 eleven room
  obtain ⟨m', hm⟩ : ∃ m, m = if mp' < 10 then mp' + 3 else mp' - 9 := ⟨_, rfl⟩
  obtain ⟨i16, r28, month, r29, e29⟩ : ∃ i16 : Std.I64, (if mp < (⟨10, by decide⟩ : Std.I64) then .ok (⟨3, by decide⟩ : Std.I64) else .ok (⟨-9, by decide⟩ : Std.I64) :
      Aeneas.Bounded.Result Std.I64) = .ok i16 ∧ ∃ month, mp + i16 = Result.ok month ∧ month.val = m' := by
    by_cases h : mp' < 10
    · have g : mp < (⟨10, by decide⟩ : Std.I64) := by change mp.val < 10; omega
      rw [ite_eq_left h] at hm
      exact ⟨_, by rw [ite_eq_left g], sum m' (by dsimp only; omega) (by omega)⟩
    · have g : ¬ mp < (⟨10, by decide⟩ : Std.I64) := by change ¬ mp.val < 10; omega
      rw [ite_eq_right h] at hm
      exact ⟨_, by rw [ite_eq_right g], sum m' (by dsimp only; omega) (by omega)⟩
  obtain ⟨i17, r30, e30⟩ := product (a := ⟨153, by decide⟩) (b := mp) 153 mp' rfl e27 (by omega)
  obtain ⟨i18, r31, e31⟩ := sum (a := i17) (b := ⟨2, by decide⟩) (153 * mp' + 2) (by dsimp only; omega) (by omega)
  obtain ⟨i19, r32, e32⟩ := quotient (b := ⟨5, by decide⟩) (153 * mp' + 2) 5 e31 rfl (by decide)
  obtain ⟨i20, r33, e33⟩ := difference (a := doy) (b := i19) (doy' - (153 * mp' + 2) / 5) (by omega) (by omega)
  obtain ⟨d', hd⟩ : ∃ d, d = doy' - (153 * mp' + 2) / 5 + 1 := ⟨_, rfl⟩
  obtain ⟨day, r34, e34⟩ := sum (a := i20) (b := ⟨1, by decide⟩) d' (by dsimp only; omega) (by omega)
  obtain ⟨i21, r35, e35⟩ := product (a := era) (b := ⟨400, by decide⟩) era' 400 e9 rfl (by omega)
  obtain ⟨i22, r36, e36⟩ := sum (a := yoe) (b := i21) (yoe' + era' * 400) (by omega) (by omega)
  obtain ⟨y', hy⟩ : ∃ y, y = yoe' + era' * 400 + if m' ≤ 2 then 1 else 0 := ⟨_, rfl⟩
  obtain ⟨i23, r37, year, r38, e38⟩ : ∃ i23 : Std.I64, (if month <= (⟨2, by decide⟩ : Std.I64) then .ok (⟨1, by decide⟩ : Std.I64) else .ok (⟨0, by decide⟩ : Std.I64) :
      Aeneas.Bounded.Result Std.I64) = .ok i23 ∧ ∃ year, i22 + i23 = Result.ok year ∧ year.val = y' := by
    by_cases h : m' ≤ 2
    · have g : month <= (⟨2, by decide⟩ : Std.I64) := by change month.val ≤ 2; omega
      rw [ite_eq_left h] at hy
      exact ⟨_, by rw [ite_eq_left g], sum y' (by dsimp only; omega) (by omega)⟩
    · have g : ¬ month <= (⟨2, by decide⟩ : Std.I64) := by change ¬ month.val ≤ 2; omega
      rw [ite_eq_right h] at hy
      exact ⟨_, by rw [ite_eq_right g], sum y' (by dsimp only; omega) (by omega)⟩
  have date := date_counts after hera (hdoe ▸ hyoe) (hdoe ▸ hdoy) hmp hm hd hy
  obtain ⟨hy1, hm1, hm12, hd1, hdm, counts⟩ := date
  have epoch := JsonClock.epoch
  have late : y' ≤ 9999 := by
    refine Nat.le_of_not_lt fun big => ?_
    obtain ⟨p, rfl⟩ : ∃ p, y' = p + 1 := ⟨y' - 1, by omega⟩
    have closed := JsonClock.beforeYear_closed p
    omega
  have fits : (stamp y' m' d' (r / 3600) (r / 60 % 60) (r % 60) t.nanos.val).length < UScalarTy.Usize.size := by
    have wide : 100 < UScalarTy.Usize.size := by decide
    have : (fraction t.nanos.val).length ≤ 10 := by unfold fraction; (repeat' split) <;> simp [three]
    simp only [stamp, four, two, List.length_append, List.length_cons, List.length_nil]; omega
  refine ⟨⟨stamp y' m' d' (r / 3600) (r / 60 % 60) (r % 60) t.nanos.val, fits⟩, ?_,
    stamp_reads ⟨hy1, late⟩ ⟨hm1, hm12⟩ ⟨hd1, hdm⟩ (by omega) (by omega) (by omega) (by change (t.nanos.val : Int) < 1000000000 at few; omega) (by omega) low high, stamp_ascii _ _ _ _ _ _ _⟩
  unfold context.codec.format_ts freshness.Timestamp.impl.seconds freshness.Timestamp.impl.nanos
  rw [bind_ok]
  dsimp only
  rw [pull₂ r1, r2, bind_ok, r3, bind_ok, r4, bind_ok, r5, bind_ok, r6, bind_ok, r7, bind_ok, r8, bind_ok, ite_eq_left positive, r9, bind_ok, r10, bind_ok,
    r11, bind_ok, r12, bind_ok, r13, bind_ok, r14, bind_ok, r15, bind_ok, r16, bind_ok, r17, bind_ok, r18, bind_ok, r19, bind_ok, r20, bind_ok,
    r21, bind_ok, r22, bind_ok, r23, bind_ok, r24, bind_ok, r25, bind_ok, r26, bind_ok, r27, bind_ok, pull r28, r29, bind_ok, r30, bind_ok,
    r31, bind_ok, r32, bind_ok, r33, bind_ok, r34, bind_ok, r35, bind_ok, r36, bind_ok, pull r37, r38, bind_ok]
  exact ((four_adds y' e38).seq ((push_adds _).seq ((two_adds m' e29).seq ((push_adds _).seq ((two_adds d' e34).seq ((push_adds _).seq
    ((two_adds _ e4).seq ((push_adds _).seq ((two_adds _ e6).seq ((push_adds _).seq ((two_adds _ e7).seq
      (fraction_adds t.nanos (by change (t.nanos.val : Int) < 1000000000 at few; omega)))))))))))) (Vec.new _) _).mpr rfl

end AuthzProof.ContextJson
