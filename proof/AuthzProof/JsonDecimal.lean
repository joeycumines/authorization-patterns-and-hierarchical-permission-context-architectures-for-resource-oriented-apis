module
public import AuthzProof.JsonNumber
public import AuthzProof.JsonInteger
public import AuthzProof.ProtoJsonInteger

/-! The integer that a decimal spelling denotes, and the word that stores it. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do

set_option linter.deprecated.syntax false

namespace AuthzProof.JsonDecimal
open Triple JsonDigits JsonRules

/-! ## The number written -/

/-- The number that a row of digits spells. -/
def number (l : Bytes) : Nat := l.foldl (fun n b => n * 10 + (b.val - 48)) 0

/-- The digits at the front. -/
def run (l : Bytes) : Bytes := l.takeWhile (fun b => decide (Digit b))

def Negative (raw : Bytes) : Prop := ∃ b t, raw = b :: t ∧ b.val = 45

/-- What follows a byte that is accepted, or everything if the first byte is not. -/
def past (p : Nat → Bool) : Bytes → Bytes
  | [] => []
  | b :: t => if p b.val then t else b :: t

def begins (p : Nat → Bool) : Bytes → Bool
  | [] => false
  | b :: _ => p b.val

def unsignedPart (raw : Bytes) : Bytes := past (· == 45) raw
def whole (raw : Bytes) : Bytes := run (unsignedPart raw)
def afterWhole (raw : Bytes) : Bytes := digits (unsignedPart raw)
def fraction (raw : Bytes) : Bytes :=
  if begins (· == 46) (afterWhole raw) then run (past (· == 46) (afterWhole raw)) else []
def afterFraction (raw : Bytes) : Bytes :=
  if begins (· == 46) (afterWhole raw) then digits (past (· == 46) (afterWhole raw)) else afterWhole raw

def exponentMark (n : Nat) : Bool := n == 101 || n == 69

def exponent (raw : Bytes) : Int :=
  if begins exponentMark (afterFraction raw) then
    let signed := past exponentMark (afterFraction raw)
    if begins (· == 45) signed then - (number (run (past (· == 45) signed)) : Int)
    else (number (run (past (· == 43) signed)) : Int)
  else 0

/-- `m` is the exact magnitude of the number written: no fraction is lost. -/
def Magnitude (raw : Bytes) (m : Nat) : Prop :=
  number (whole raw ++ fraction raw) * 10 ^ (exponent raw).toNat =
    m * 10 ^ ((fraction raw).length + (-exponent raw).toNat)

/-- The exact integer written, if the number is one. -/
def Denotes (raw : Bytes) (v : Int) : Prop :=
  Number raw [] ∧ ∃ m : Nat, Magnitude raw m ∧ ((Negative raw ∧ v = -(m : Int)) ∨ (¬ Negative raw ∧ v = m))

def bits (width : Std.U8) : Nat := if width.val = 32 then 32 else 64

def InRange (width : Std.U8) (unsigned : Bool) (v : Int) : Prop :=
  if unsigned then 0 ≤ v ∧ v < 2 ^ bits width
  else -(2 ^ (bits width - 1)) ≤ v ∧ v < 2 ^ (bits width - 1)

/-- An integer field takes the exact integer written, in two's complement at its width. -/
inductive IntegerText (raw : Bytes) (width : Std.U8) (unsigned : Bool) :
    core.result.Result Std.U64 wire.DecodeError → Prop
  | value {v : Int} {word : Std.U64} (written : Denotes raw v) (range : InRange width unsigned v)
      (stored : (word.val : Int) = v % 2 ^ bits width) : IntegerText raw width unsigned (.Ok word)
  | malformed (none : ¬ ∃ v, Denotes raw v ∧ InRange width unsigned v) :
      IntegerText raw width unsigned (.Err .Malformed)

theorem Magnitude.unique {raw m n} (h : Magnitude raw m) (h' : Magnitude raw n) : m = n :=
  Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide)) (h.symm.trans h')

theorem Denotes.unique {raw v w} (h : Denotes raw v) (h' : Denotes raw w) : v = w := by
  obtain ⟨_, m, hm, hv⟩ := h
  obtain ⟨_, n, hn, hw⟩ := h'
  have := hm.unique hn
  grind

theorem IntegerText.unique {raw width unsigned a b} (h : IntegerText raw width unsigned a)
    (h' : IntegerText raw width unsigned b) : a = b := by
  cases h with
  | value written range stored =>
    cases h' with
    | value written' _ stored' =>
      have := written.unique written'
      subst this
      exact congrArg _ (UScalar.val_inj (Int.ofNat.inj (stored.trans stored'.symm)))
    | malformed none => exact (none ⟨_, written, range⟩).elim
  | malformed none =>
    cases h' with
    | value written range _ => exact (none ⟨_, written, range⟩).elim
    | malformed _ => rfl

/-! ## Numbers and places -/

theorem number_push (a : Bytes) (x : Std.U8) : number (a ++ [x]) = number a * 10 + (x.val - 48) := by
  simp [number]

theorem number_append (a b : Bytes) : number (a ++ b) = number a * 10 ^ b.length + number b := by
  induction b generalizing a with
  | nil => simp [number]
  | cons x b ih =>
    have split : a ++ x :: b = (a ++ [x]) ++ b := by simp
    have one : number [x] = x.val - 48 := by simp [number]
    rw [split, ih, number_push, show x :: b = [x] ++ b from rfl, ih [x], one, List.length_append,
      List.length_singleton, Nat.add_comm 1, Nat.pow_succ]
    grind

theorem number_cons (x : Std.U8) (l : Bytes) : number (x :: l) = (x.val - 48) * 10 ^ l.length + number l := by
  have := number_append [x] l
  simpa [number] using this

theorem number_zeros {l : Bytes} (h : ∀ b ∈ l, b.val = 48) : number l = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [number_cons, ih fun b m => h b (by simp [m]), h x (by simp)]; simp

theorem number_lt {l : Bytes} (h : Digits l) : number l < 10 ^ l.length := by
  induction l with
  | nil => simp [number]
  | cons x l ih =>
    have small := ih fun b m => h b (by simp [m])
    have := h x (by simp)
    have := Nat.mul_le_mul_right (10 ^ l.length) (show x.val - 48 ≤ 9 by omega)
    rw [number_cons, List.length_cons, Nat.pow_succ]
    omega

theorem number_ge {b : Std.U8} {l : Bytes} (h : 49 ≤ b.val) : 10 ^ l.length ≤ number (b :: l) := by
  have := number_append [b] l
  have one : 1 ≤ number [b] := by simp [number]; omega
  have := Nat.mul_le_mul_right (10 ^ l.length) one
  simp only [List.singleton_append] at *
  omega

theorem run_append_digits (l : Bytes) : run l ++ digits l = l := List.takeWhile_append_dropWhile

theorem run_digits (l : Bytes) : Digits (run l) := fun b h =>
  of_decide_eq_true (List.all_eq_true.mp (List.all_takeWhile (l := l)) b h)

theorem run_length_le (l : Bytes) : (run l).length ≤ l.length := (List.takeWhile_sublist _).length_le

/-- The scale that remains once the zeros at the end are counted. -/
theorem scaled_iff {D S z f m : Nat} {e : Int} (split : D = S * 10 ^ z) (odd : S % 10 ≠ 0) :
    D * 10 ^ e.toNat = m * 10 ^ (f + (-e).toNat) ↔
      0 ≤ e - f + z ∧ m = S * 10 ^ (e - f + z).toNat := by
  have pos (n : Nat) : 0 < 10 ^ n := Nat.pow_pos (by decide)
  subst split
  rw [Nat.mul_assoc, ← Nat.pow_add]
  by_cases h : 0 ≤ e - f + z
  · have : z + e.toNat = (e - f + z).toNat + (f + (-e).toNat) := by omega
    rw [this, Nat.pow_add]
    exact ⟨fun same => ⟨h, (Nat.eq_of_mul_eq_mul_right (pos (f + (-e).toNat)) (by simpa only [Nat.mul_assoc] using same)).symm⟩, fun same => by rw [same.2, Nat.mul_assoc]⟩
  · refine ⟨fun same => ?_, fun same => (h same.1).elim⟩
    obtain ⟨k, hk⟩ : ∃ k, f + (-e).toNat = (k + 1) + (z + e.toNat) := ⟨f + (-e).toNat - (z + e.toNat) - 1, by omega⟩
    rw [hk, Nat.pow_add _ (k + 1), ← Nat.mul_assoc] at same
    have := Nat.eq_of_mul_eq_mul_right (pos _) same
    rw [Nat.pow_succ, ← Nat.mul_assoc] at this
    omega

/-! ## The loops -/

theorem drop_at {l : Bytes} {i : Nat} {x} (read : l[i]? = some x) : l.drop i = x :: l.drop (i + 1) := by
  obtain ⟨valid, h⟩ := List.getElem?_eq_some_iff.mp read
  rw [List.drop_eq_getElem_cons valid, h]

theorem run_yes {b : Std.U8} {t} (h : 48 ≤ b.val ∧ b.val ≤ 57) : run (b :: t) = b :: run t :=
  List.takeWhile_cons_of_pos (decide_eq_true h)

theorem run_no {b : Std.U8} {t} (h : ¬ (48 ≤ b.val ∧ b.val ≤ 57)) : run (b :: t) = [] :=
  List.takeWhile_cons_of_neg fun d => h (of_decide_eq_true d)

theorem digits_drop (l : Bytes) : digits l = l.drop (run l).length := by
  conv => rhs; arg 2; rw [← run_append_digits l]
  simp

theorem collect_exact (raw : Slice Std.U8) (start : Std.Usize) (out : alloc.vec.Vec Std.U8) :
    ⦃⌜Short raw ∧ start.val ≤ raw.val.length ∧ out.val.length ≤ start.val⌝⦄
    json.scalar.collect_digits raw start out
    ⦃⇓ r => ⌜r.1.val = start.val + (run (raw.val.drop start.val)).length ∧
      r.2.val = out.val ++ run (raw.val.drop start.val)⌝⦄ := by
  refine total_iff.mpr fun ⟨short, le, few⟩ => total (P := True) ?_ trivial
  exact loop_total (body := fun (s : Std.Usize × alloc.vec.Vec Std.U8) =>
      json.scalar.collect_digits_loop.body raw s.1 s.2)
    (fun s => s.1.val ≤ raw.val.length ∧ s.2.val.length ≤ s.1.val ∧
      s.1.val + (run (raw.val.drop s.1.val)).length = start.val + (run (raw.val.drop start.val)).length ∧
      s.2.val ++ run (raw.val.drop s.1.val) = out.val ++ run (raw.val.drop start.val))
    (fun s => raw.val.length - s.1.val) _
    (by
      rintro ⟨i, got⟩ ⟨inside, _, place, all⟩
      dsimp only at *
      have none : raw.val.length ≤ i.val → run (raw.val.drop i.val) = [] := fun h => by
        rw [List.drop_eq_nil_iff.mpr h]; rfl
      have yes : ∀ x : Std.U8, raw.val[i.val]? = some x → 48 ≤ x.val ∧ x.val ≤ 57 →
          run (raw.val.drop i.val) = x :: run (raw.val.drop (i.val + 1)) := fun x h d => by
        rw [drop_at h, run_yes d]
      have no : ∀ x : Std.U8, raw.val[i.val]? = some x → ¬ (48 ≤ x.val ∧ x.val ≤ 57) →
          run (raw.val.drop i.val) = [] := fun x h d => by
        rw [drop_at h, run_no d]
      unfold json.scalar.collect_digits_loop.body
      mvcgen <;> grind)
    (start, out) ⟨le, few, rfl, rfl⟩ (by simp only [LoopBound.steps]; grind)

/-- An exponent beyond the cap stays beyond it, and any other is exact. -/
def Saturated (e : Int) (n : Nat) : Prop := e = n ∨ (10000000 ≤ e ∧ 10000000 ≤ n)

theorem exponent_exact (raw : Slice Std.U8) (start : Std.Usize) :
    ⦃⌜Short raw ∧ start.val ≤ raw.val.length⌝⦄ json.scalar.scan_exponent raw start
    ⦃⇓ r => ⌜0 ≤ r.val ∧ r.val < 100000000 ∧ Saturated r.val (number (run (raw.val.drop start.val)))⌝⦄ := by
  refine total_iff.mpr fun ⟨short, le⟩ => total (P := True) ?_ trivial
  exact loop_total (body := fun (s : Std.Usize × Std.I64) => json.scalar.scan_exponent_loop.body raw s.1 s.2)
    (fun s => s.1.val ≤ raw.val.length ∧ 0 ≤ s.2.val ∧ s.2.val < 100000000 ∧
      ∃ seen, run (raw.val.drop start.val) = seen ++ run (raw.val.drop s.1.val) ∧ Saturated s.2.val (number seen))
    (fun s => raw.val.length - s.1.val) _
    (by
      rintro ⟨i, e⟩ ⟨inside, low, high, seen, all, near⟩
      dsimp only at *
      have none : raw.val.length ≤ i.val → run (raw.val.drop i.val) = [] := fun h => by
        rw [List.drop_eq_nil_iff.mpr h]; rfl
      have yes : ∀ x : Std.U8, raw.val[i.val]? = some x → 48 ≤ x.val ∧ x.val ≤ 57 →
          run (raw.val.drop start.val) = (seen ++ [x]) ++ run (raw.val.drop (i.val + 1)) := fun x h d => by
        rw [all, drop_at h, run_yes d]; simp
      have no : ∀ x : Std.U8, raw.val[i.val]? = some x → ¬ (48 ≤ x.val ∧ x.val ≤ 57) →
          run (raw.val.drop i.val) = [] := fun x h d => by
        rw [drop_at h, run_no d]
      have push := number_push seen
      unfold Saturated at *
      unfold json.scalar.scan_exponent_loop.body json.scalar.max_exponent
      mvcgen
      all_goals first
        | grind [signed_val]
        | (refine ⟨by grind [signed_val], by grind [signed_val], by grind [signed_val], by grind [signed_val],
            _, yes _ (by assumption) (by grind), ?_⟩; grind [signed_val]))
    (start, ⟨0, by decide⟩) ⟨le, by simp, by simp, [], by simp, .inl (by simp [number])⟩
    (by simp only [LoopBound.steps]; grind)

/-- The zeros at the front end at `r`. -/
theorem leading_exact (l : Slice Std.U8) :
    ⦃⌜Short l⌝⦄ json.scalar.trim_leading_zeros l
    ⦃⇓ r => ⌜r.val ≤ l.val.length ∧ (∀ (i : Nat) x, i < r.val → l.val[i]? = some x → x.val = 48) ∧
      ∀ x, l.val[r.val]? = some x → x.val ≠ 48⌝⦄ := by
  refine total_iff.mpr fun short => total (P := True) ?_ trivial
  exact loop_total (body := fun i => json.scalar.trim_leading_zeros_loop.body l i)
    (fun r => r.val ≤ l.val.length ∧ ∀ (i : Nat) x, i < r.val → l.val[i]? = some x → x.val = 48)
    (fun i => l.val.length - i.val) _
    (by
      intro i inv
      unfold json.scalar.trim_leading_zeros_loop.body
      mvcgen <;> (try simp only [Primitives.uscalar_eq_iff] at *) <;> grind)
    ⟨0, by decide⟩ ⟨Nat.zero_le _, by simp⟩ (by simp only [LoopBound.steps]; grind)

/-- The zeros at the end begin at `r`. -/
theorem trailing_exact (l : Slice Std.U8) (first : Std.Usize) :
    ⦃⌜l.val.length < 2 ^ 40 ∧ first.val ≤ l.val.length⌝⦄ json.scalar.trim_trailing_zeros l first
    ⦃⇓ r => ⌜first.val ≤ r.val ∧ r.val ≤ l.val.length ∧
      (∀ (i : Nat) x, r.val ≤ i → l.val[i]? = some x → x.val = 48) ∧
      ∀ x, first.val < r.val → l.val[r.val - 1]? = some x → x.val ≠ 48⌝⦄ := by
  refine total_iff.mpr fun ⟨short, le⟩ => total (P := True) ?_ trivial
  exact loop_total (body := fun i => json.scalar.trim_trailing_zeros_loop.body l first i)
    (fun r => first.val ≤ r.val ∧ r.val ≤ l.val.length ∧
      ∀ (i : Nat) x, r.val ≤ i → l.val[i]? = some x → x.val = 48) (fun i => i.val) _
    (by
      intro i inv
      unfold json.scalar.trim_trailing_zeros_loop.body
      mvcgen <;> (try simp only [Primitives.uscalar_eq_iff] at *) <;> grind)
    l.len ⟨by simpa using le, by simp, by intro i x h; simp at h; grind⟩ (by simp only [LoopBound.steps]; grind)

theorem magnitude_exact (l : Slice Std.U8) (first last : Std.Usize) :
    ⦃⌜Short l ∧ Digits l.val ∧ first.val ≤ last.val ∧ last.val ≤ l.val.length⌝⦄
    json.scalar.parse_magnitude l first last
    ⦃⇓ r => ⌜ProtoJson.NaturalWord (number ((l.val.take last.val).drop first.val)) r⌝⦄ := by
  refine total_iff.mpr fun ⟨short, all, le, room⟩ => total (P := True) ?_ trivial
  exact loop_total (body := fun (s : Std.U64 × Std.Usize) => json.scalar.parse_magnitude_loop.body l last s.1 s.2)
    (fun s => s.2.val ≤ last.val ∧ ∃ seen, (l.val.take last.val).drop first.val =
      seen ++ (l.val.take last.val).drop s.2.val ∧ s.1.val = number seen)
    (fun s => last.val - s.2.val) _
    (by
      rintro ⟨m, i⟩ ⟨inside, seen, split, value⟩
      have digit : ∀ (i : Nat) x, l.val[i]? = some x → 48 ≤ x.val ∧ x.val ≤ 57 := fun _ _ => all.at
      dsimp only at *
      have step : ∀ x : Std.U8, i.val < last.val → l.val[i.val]? = some x →
          (l.val.take last.val).drop first.val = (seen ++ [x]) ++ (l.val.take last.val).drop (i.val + 1) :=
        fun x h read => by
          rw [split, drop_at (x := x) (by rw [List.getElem?_take_of_lt h]; exact read)]; simp
      have ended : ¬ i.val < last.val → number ((l.val.take last.val).drop first.val) = m.val := fun h => by
        rw [split, List.drop_eq_nil_iff.mpr (by simp; omega), List.append_nil, value]
      have grown : ∀ x : Std.U8, i.val < last.val → l.val[i.val]? = some x →
          m.val * 10 + (x.val - 48) ≤ number ((l.val.take last.val).drop first.val) := fun x h read => by
        have big := Nat.mul_le_mul_left (number (seen ++ [x]))
          (Nat.pow_pos (n := ((l.val.take last.val).drop (i.val + 1)).length) (show 0 < 10 by decide))
        rw [step x h read, number_append, value, ← number_push]
        omega
      have push := number_push seen
      unfold json.scalar.parse_magnitude_loop.body
      mvcgen
      all_goals first
        | grind
        | exact .overflow (by grind)
        | exact .fits (ended (by grind)).symm
        | exact ⟨by grind, _, step _ (by grind) (by assumption), by grind⟩
        | exact ⟨⟨by grind, _, step _ (by grind) (by assumption), by grind⟩, by grind⟩)
    (⟨0, by decide⟩, first) ⟨le, [], rfl, rfl⟩ (by simp only [LoopBound.steps]; grind)

/-! ## Storing the value -/

/-- Digits without the zeros at either end, once some digit is not zero. -/
theorem significant {l : Bytes} (all : Digits l) {first last : Nat} (inside : first ≤ last)
    (room : last ≤ l.length) (front : ∀ (i : Nat) x, i < first → l[i]? = some x → x.val = 48)
    (head : ∀ x, l[first]? = some x → x.val ≠ 48)
    (back : ∀ (i : Nat) x, last ≤ i → l[i]? = some x → x.val = 48)
    (tail : ∀ x, first < last → l[last - 1]? = some x → x.val ≠ 48) (some : first < l.length) :
    first < last ∧ number l = number ((l.take last).drop first) * 10 ^ (l.length - last) ∧
      number ((l.take last).drop first) % 10 ≠ 0 ∧
      10 ^ (last - first - 1) ≤ number ((l.take last).drop first) := by
  have proper : first < last := by
    refine Nat.lt_of_le_of_ne inside fun same => ?_
    subst same
    have := List.getElem?_eq_getElem some
    exact head _ this (back _ _ (Nat.le_refl _) this)
  refine ⟨proper, ?_, ?_, ?_⟩
  · have zeros : number (l.drop last) = 0 := number_zeros fun b m => by
      obtain ⟨i, _, h⟩ := List.getElem_of_mem m
      exact back (last + i) b (by omega) (by rw [← h, ← List.getElem?_drop]; exact List.getElem?_eq_getElem _)
    have lead : number ((l.take last).take first) = 0 := number_zeros fun b m => by
      obtain ⟨i, valid, h⟩ := List.getElem_of_mem m
      simp only [List.length_take] at valid
      refine front i b (by omega) ?_
      rw [← h, List.getElem_take, List.getElem_take]
      exact List.getElem?_eq_getElem _
    conv => lhs; rw [← List.take_append_drop last l, number_append, zeros,
      ← List.take_append_drop first (l.take last), number_append, lead]
    simp
  · have at_ := List.getElem?_eq_getElem (show last - 1 < l.length by omega)
    have odd := tail _ proper at_
    have digit := all _ (List.mem_of_getElem? at_)
    have split : (l.take last).drop first = (l.take (last - 1)).drop first ++ [l[last - 1]] := by
      have : last = last - 1 + 1 := by omega
      conv => lhs; rw [this, List.take_add_one, at_]
      rw [List.drop_append_of_le_length (by simp; omega)]
      rfl
    rw [split, number_push]
    omega
  · have at_ := List.getElem?_eq_getElem some
    have big := head _ at_
    have digit := all _ (List.mem_of_getElem? at_)
    rw [drop_at (l := l.take last) (x := l[first]) (by rw [List.getElem?_take_of_lt proper]; exact at_)]
    have := number_ge (b := l[first]) (l := (l.take last).drop (first + 1)) (by omega)
    simpa [Nat.min_eq_left room, Nat.sub_sub] using this

/-- What the reader holds once it has walked the text. -/
structure Parts (raw : Bytes) (negative : Bool) (ds : Bytes) (frac exp : Int) : Prop where
  sign : negative = true ↔ Negative raw
  digits : ds = whole raw ++ fraction raw
  frac : frac = (fraction raw).length
  near : exp = exponent raw ∨ (10000000 ≤ exp ∧ 10000000 ≤ exponent raw) ∨
    (exp ≤ -10000000 ∧ exponent raw ≤ -10000000)
  low : -100000000 < exp
  high : exp < 100000000

/-- A cut-off exponent decides as the true one does, for any text of an accepted document. -/
theorem Parts.magnitude {raw : Bytes} {negative ds} {frac exp : Int} (parts : Parts raw negative ds frac exp)
    (short : raw.length ≤ 8388608) (few : ds.length ≤ raw.length) {S z : Nat}
    (split : number ds = S * 10 ^ z) (odd : S % 10 ≠ 0) (tail : z ≤ ds.length) :
    (exp - frac + z < 0 → ∀ m, ¬ Magnitude raw m) ∧
    (0 ≤ exp - frac + z → ∀ m, Magnitude raw m → S * 10 ^ (min (exp - frac + z).toNat 30) ≤ m) ∧
    (0 ≤ exp - frac + z → exp - frac + z ≤ 30 → Magnitude raw (S * 10 ^ (exp - frac + z).toNat)) := by
  have ⟨_, digits, fracIs, near, _, _⟩ := parts
  subst digits fracIs
  have same m := scaled_iff (m := m) (f := (fraction raw).length) (e := exponent raw) split odd
  have le : (fraction raw).length ≤ (whole raw ++ fraction raw).length := by simp
  unfold Magnitude
  refine ⟨fun neg m h => ?_, fun pos m h => ?_, fun pos small => ?_⟩
  · have := ((same m).mp h).1
    omega
  · obtain ⟨_, rfl⟩ := (same m).mp h
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  · refine (same _).mpr ⟨by omega, ?_⟩
    congr 2
    omega

private theorem two_64 : (2 : Int) ^ 64 = 18446744073709551616 := by decide
private theorem two_63 : (2 : Int) ^ 63 = 9223372036854775808 := by decide
private theorem two_32 : (2 : Int) ^ 32 = 4294967296 := by decide
private theorem two_31 : (2 : Int) ^ 31 = 2147483648 := by decide

private theorem range_wide {width : Std.U8} (h : width.val ≠ 32) {unsigned v} : InRange width unsigned v ↔
    if unsigned then 0 ≤ v ∧ v < 18446744073709551616
    else -9223372036854775808 ≤ v ∧ v < 9223372036854775808 := by
  simp only [InRange, bits, h, ite_false, two_64, show 64 - 1 = 63 from rfl, two_63]

private theorem range_narrow {width : Std.U8} (h : width.val = 32) {unsigned v} : InRange width unsigned v ↔
    if unsigned then 0 ≤ v ∧ v < 4294967296 else -2147483648 ≤ v ∧ v < 2147483648 := by
  simp only [InRange, bits, h, ite_true, two_32, show 32 - 1 = 31 from rfl, two_31]

private theorem stored_wide {width : Std.U8} (h : width.val ≠ 32) : (2 : Int) ^ bits width = 18446744073709551616 := by
  simp only [bits, h, ite_false, two_64]

private theorem stored_narrow {width : Std.U8} (h : width.val = 32) : (2 : Int) ^ bits width = 4294967296 := by
  simp only [bits, h, ite_true, two_32]

private def signedValue (negative : Bool) (m : Nat) : Int := if negative then -m else m

private theorem denotes {raw : Bytes} {negative : Bool} {m : Nat} (valid : Number raw [])
    (sign : negative = true ↔ Negative raw) (mag : Magnitude raw m) : Denotes raw (signedValue negative m) := by
  refine ⟨valid, m, mag, ?_⟩
  cases negative
  · exact .inr ⟨fun h => (Bool.false_ne_true (sign.mpr h)), rfl⟩
  · exact .inl ⟨sign.mp rfl, rfl⟩

private theorem refused_range {raw : Bytes} {negative width unsigned} {m : Nat} (valid : Number raw [])
    (sign : negative = true ↔ Negative raw) (mag : Magnitude raw m)
    (outside : ¬ InRange width unsigned (signedValue negative m)) :
    IntegerText raw width unsigned (.Err .Malformed) :=
  .malformed fun ⟨_, written, range⟩ => outside (written.unique (denotes valid sign mag) ▸ range)

private theorem refused_number {raw : Bytes} {width unsigned} (bad : ¬ Number raw []) :
    IntegerText raw width unsigned (.Err .Malformed) := .malformed fun ⟨_, written, _⟩ => bad written.1

private theorem refused_large {raw : Bytes} {width unsigned}
    (large : ∀ m, Magnitude raw m → 18446744073709551616 ≤ m) : IntegerText raw width unsigned (.Err .Malformed) := by
  refine .malformed fun ⟨v, ⟨_, m, mag, form⟩, range⟩ => ?_
  have := large m mag
  by_cases w : width.val = 32
  · rw [range_narrow w] at range; split at range <;> omega
  · rw [range_wide w] at range; split at range <;> omega

private theorem too_large {width unsigned} {negative : Bool} {m : Nat} (h : 18446744073709551616 ≤ m) :
    ¬ InRange width unsigned (signedValue negative m) := by
  intro range
  unfold signedValue at range
  by_cases w : width.val = 32
  · rw [range_narrow w] at range; split at range <;> split at range <;> omega
  · rw [range_wide w] at range; split at range <;> split at range <;> omega

private theorem zero_word {raw : Bytes} {negative : Bool} {width unsigned} (valid : Number raw [])
    (sign : negative = true ↔ Negative raw) (mag : Magnitude raw 0) :
    IntegerText raw width unsigned (.Ok ⟨0, by decide⟩) := by
  have zero : signedValue negative 0 = 0 := by cases negative <;> rfl
  refine .value (zero ▸ denotes valid sign mag) ?_ (by simp)
  by_cases w : width.val = 32
  · rw [range_narrow w]; split <;> omega
  · rw [range_wide w]; split <;> omega

set_option maxHeartbeats 4000000 in
private theorem stored_exact {Q : core.result.Result Std.U64 wire.DecodeError → Prop} {word : Std.U64}
    {width : Std.U8} {unsigned negative : Bool} (some : 0 < word.val)
    (no : ¬ InRange width unsigned (signedValue negative word.val) → Q (.Err .Malformed))
    (yes : ∀ {out : Std.U64}, InRange width unsigned (signedValue negative word.val) →
      (out.val : Int) = signedValue negative word.val % 2 ^ bits width → Q (.Ok out)) :
    ⦃⌜True⌝⦄ (show Aeneas.Bounded.Result (core.result.Result Std.U64 wire.DecodeError) from do
        if unsigned
        then
          if negative
          then Result.ok (core.result.Result.Err wire.DecodeError.Malformed)
          else
            if width = (⟨32, by decide⟩ : Std.U8)
            then
              let i11 ← lift (UScalar.cast .U64 core.num.U32.MAX)
              if word > i11
              then Result.ok (core.result.Result.Err wire.DecodeError.Malformed)
              else Result.ok (core.result.Result.Ok word)
            else Result.ok (core.result.Result.Ok word)
        else
          if width = (⟨32, by decide⟩ : Std.U8)
          then
            if negative
            then
              if word > (⟨2147483648, by decide⟩ : Std.U64)
              then Result.ok (core.result.Result.Err wire.DecodeError.Malformed)
              else
                if word = (⟨0, by decide⟩ : Std.U64)
                then Result.ok (core.result.Result.Ok (⟨0, by decide⟩ : Std.U64))
                else
                  let i11 ← core.num.U64.MAX - word
                  let i12 ← i11 + (⟨1, by decide⟩ : Std.U64)
                  let i13 ← lift (UScalar.cast .U32 i12)
                  let signed ← lift (UScalar.cast .U64 i13)
                  Result.ok (core.result.Result.Ok signed)
            else
              if word > (⟨2147483647, by decide⟩ : Std.U64)
              then Result.ok (core.result.Result.Err wire.DecodeError.Malformed)
              else Result.ok (core.result.Result.Ok word)
          else
            if negative
            then
              if word > (⟨9223372036854775808, by decide⟩ : Std.U64)
              then Result.ok (core.result.Result.Err wire.DecodeError.Malformed)
              else
                if word = (⟨0, by decide⟩ : Std.U64)
                then Result.ok (core.result.Result.Ok (⟨0, by decide⟩ : Std.U64))
                else let i11 ← core.num.U64.MAX - word
                     let i12 ← i11 + (⟨1, by decide⟩ : Std.U64)
                     Result.ok (core.result.Result.Ok i12)
            else
              if word > (⟨9223372036854775807, by decide⟩ : Std.U64)
              then Result.ok (core.result.Result.Err wire.DecodeError.Malformed)
              else Result.ok (core.result.Result.Ok word)) ⦃⇓ r => ⌜Q r⌝⦄ := by
  have positive (h : ¬ word = ⟨0, by decide⟩) : 0 < word.val :=
    Nat.pos_of_ne_zero fun e => h (UScalar.val_inj e)
  have zero (h : word = ⟨0, by decide⟩) : word.val = 0 := congrArg UScalar.val h
  have bound := word.bound
  by_cases narrow : width.val = 32
  · have literal : width = ⟨32, by decide⟩ := UScalar.val_inj narrow
    rw [range_narrow narrow] at no
    rw [range_narrow narrow, stored_narrow narrow] at yes
    simp only [literal, ite_true]
    cases unsigned <;> cases negative <;>
      simp only [signedValue, ite_true, ite_false, Bool.false_eq_true] at no yes ⊢ <;> mvcgen -trivial <;>
      first | (exact no (by grind)) | (exact yes (by grind) (by grind)) | grind
  · have literal : width ≠ ⟨32, by decide⟩ := fun e => narrow (congrArg UScalar.val e)
    rw [range_wide narrow] at no
    rw [range_wide narrow, stored_wide narrow] at yes
    simp only [literal, ite_false]
    cases unsigned <;> cases negative <;>
      simp only [signedValue, ite_true, ite_false, Bool.false_eq_true] at no yes ⊢ <;> mvcgen -trivial <;>
      first | (exact no (by grind)) | (exact yes (by grind) (by grind)) | grind

/-! ## Reading the text -/

theorem Number.unique {l a b : Bytes} (h : Number l a) (h' : Number l b) : a = b := by
  obtain ⟨_, _, _, s, w, f, e⟩ := h
  obtain ⟨_, _, _, s', w', f', e'⟩ := h'
  cases s.unique s'; cases w.unique w'; cases f.unique f'
  exact e.unique e'

theorem collect_from (raw : Slice Std.U8) (start : Std.Usize) (out : alloc.vec.Vec Std.U8) (short : Short raw)
    (le : start.val ≤ raw.val.length) (few : out.val.length ≤ start.val) :
    ⦃⌜True⌝⦄ json.scalar.collect_digits raw start out
    ⦃⇓ r => ⌜r.1.val ≤ raw.val.length ∧ r.2.val = out.val ++ run (raw.val.drop start.val) ∧
      r.2.val.length ≤ r.1.val ∧ raw.val.drop r.1.val = digits (raw.val.drop start.val)⌝⦄ :=
  total_iff.mpr fun _ => by
    obtain ⟨r, e, place, all⟩ := total (collect_exact raw start out) ⟨short, le, few⟩
    have := run_length_le (raw.val.drop start.val)
    refine ⟨r, e, by simp at this; omega, all, by rw [all]; simp; omega, ?_⟩
    rw [place, digits_drop, List.drop_drop]

theorem less (a b : Std.Usize) {n : Nat} (le : b.val ≤ a.val) (n_eq : a.val - b.val = n) :
    ⦃⌜True⌝⦄ (a - b : Aeneas.Bounded.Result Std.Usize) ⦃⇓ c => ⌜c.val = n⌝⦄ :=
  total_iff.mpr fun _ => by
    obtain ⟨r, e, h⟩ := total (Triple.sub_spec a b) le
    exact ⟨r, e, h.trans n_eq⟩

theorem unsigned_cast (x : Std.I64) (h : 0 ≤ x.val) : (IScalar.hcast .Usize x).val = x.val.toNat := by
  have := x.bound
  simp only [IScalar.hcast, UScalar.wrap, usize_size, i64_half] at *
  omega

/-- Prove a shared continuation once, from what every use of it guarantees. -/
macro "share " k:ident every:ident " : " q:term " => " post:term : tactic => `(tactic| (
  extract_lets -underBinder +onlyGivenNames $k:ident
  refine (fun ($every : ∀ a, ($q) a → ⦃⌜True⌝⦄ $k a ⦃⇓ r => ⌜$post r⌝⦄) => ?_ : _ → _) ?_
  (focus clear_value $k:ident)
  (rotate_left; simp (config := { zeta := false, zetaHave := false }) only [$k:ident]; rotate_left)))

theorem begins_at {l : Bytes} {i : Nat} {b} (p : Nat → Bool) (read : l[i]? = some b) :
    begins p (l.drop i) = p b.val := by rw [drop_at read]; rfl

theorem past_yes {l : Bytes} {i : Nat} {b} {p : Nat → Bool} (read : l[i]? = some b) (h : p b.val = true) :
    past p (l.drop i) = l.drop (i + 1) := by rw [drop_at read]; simp [past, h]

theorem past_no {l : Bytes} {i : Nat} {b} {p : Nat → Bool} (read : l[i]? = some b) (h : p b.val = false) :
    past p (l.drop i) = l.drop i := by rw [drop_at read]; simp [past, h]

theorem begins_end {l : Bytes} {i : Nat} (p : Nat → Bool) (h : l.length ≤ i) :
    begins p (l.drop i) = false := by rw [List.drop_eq_nil_iff.mpr h]; rfl

theorem past_end {l : Bytes} {i : Nat} (p : Nat → Bool) (h : l.length ≤ i) :
    past p (l.drop i) = l.drop i := by rw [List.drop_eq_nil_iff.mpr h]; rfl

set_option maxHeartbeats 4000000 in
/-- The exact integer of any text an accepted document can hold. -/
theorem parse_integer_exact (raw : Slice Std.U8) (width : Std.U8) (unsigned : Bool) :
    ⦃⌜raw.val.length ≤ 8388608⌝⦄ json.scalar.parse_integer raw width unsigned
    ⦃⇓ r => ⌜IntegerText raw.val width unsigned r⌝⦄ := by
  refine total_iff.mpr fun short => total (P := True) ?_ trivial
  have len : raw.len.val = raw.val.length := by simp
  unfold json.scalar.parse_integer
  refine cut (fun r => Scanned raw.val 0 r) (total_iff.mpr fun _ => ?_) fun r h => ?_
  · obtain ⟨r, run, _⟩ := JsonScanNumber.scan_number_spec raw ⟨0, by decide⟩ (Nat.zero_le _)
    exact ⟨r, run, of_ok (number_any raw _) trivial run⟩
  rcases r with stop | _
  case Err => exact total_iff.mpr fun _ => ⟨_, rfl, refused_number (h [])⟩
  obtain ⟨first, room, read⟩ := h
  tidy
  extract_lets -underBinder +onlyGivenNames i
  refine arms (fun differ => total_iff.mpr fun _ => ⟨_, rfl, refused_number fun valid => ?_⟩) fun same => ?_
  · have rest : raw.val.drop stop.val = [] := Number.unique read valid
    have := List.drop_eq_nil_iff.mp rest
    grind
  have ended : stop.val = raw.val.length := by grind
  have valid : Number raw.val [] := by
    have := read
    unfold NumberAt at this
    rwa [ended, List.drop_length] at this
  have full : 0 < raw.val.length := by omega
  refine cut (fun b => raw.val[0]? = some b) (by steps) fun head at0 => ?_
  share signed every : (fun p : Std.Usize × Bool => p.1.val ≤ 1 ∧ (p.2 = true ↔ Negative raw.val) ∧
    raw.val.drop p.1.val = unsignedPart raw.val) => (IntegerText raw.val width unsigned)
  · have start : raw.val = raw.val.drop 0 := rfl
    have neg : Negative raw.val ↔ head.val = 45 := by
      unfold Negative
      rw [show raw.val = head :: raw.val.drop 1 from drop_at at0]
      exact ⟨fun ⟨_, _, e, v⟩ => by cases e; exact v, fun v => ⟨_, _, rfl, v⟩⟩
    refine arms (fun minus => ?_) fun plus => ?_
    · have v : head.val = 45 := congrArg UScalar.val minus
      refine cut (fun x : Std.Usize => x.val = 1) (by steps) fun x hx => ?_
      refine every _ ⟨by simp [hx], by simp [neg, v], ?_⟩
      have := past_yes (p := (· == 45)) at0 (by simp [v])
      simpa [hx, unsignedPart] using this.symm
    · have v : head.val ≠ 45 := fun e => plus (UScalar.val_inj e)
      refine every _ ⟨by simp, by simp [neg, v], ?_⟩
      have := past_no (p := (· == 45)) at0 (by simp [v])
      simpa [unsignedPart] using this.symm
  rintro ⟨i, negative⟩ ⟨small, sign, rest⟩
  tidy
  refine cut (fun r : Std.Usize × alloc.vec.Vec Std.U8 => r.1.val ≤ raw.val.length ∧
      r.2.val = whole raw.val ∧ r.2.val.length ≤ r.1.val ∧ raw.val.drop r.1.val = afterWhole raw.val)
    (total_iff.mpr fun _ => ?_) fun ⟨i, digits⟩ ⟨inside, hd, few, rest⟩ => ?_
  · obtain ⟨r, e, a, b, c, d⟩ := total (collect_from raw i (alloc.vec.Vec.new Std.U8) (by grind)
      (Nat.le_trans small full) (by simp)) trivial
    exact ⟨r, e, a, by simpa [rest, whole] using b, c, by simpa [rest, afterWhole] using d⟩
  dsimp only at inside hd few rest
  tidy
  share fraction every : (fun r : Std.Usize × alloc.vec.Vec Std.U8 × Std.I64 =>
    r.1.val ≤ raw.val.length ∧ r.2.1.val = whole raw.val ++ JsonDecimal.fraction raw.val ∧
    r.2.1.val.length ≤ raw.val.length ∧
    r.2.2.val = (JsonDecimal.fraction raw.val).length ∧ raw.val.drop r.1.val = afterFraction raw.val) =>
      (IntegerText raw.val width unsigned)
  · have noDot (no : begins (· == 46) (afterWhole raw.val) = false) :
        ⦃⌜True⌝⦄ fraction (i, digits, ⟨0, by decide⟩) ⦃⇓ r => ⌜IntegerText raw.val width unsigned r⌝⦄ := by
      refine every _ ⟨inside, ?_, Nat.le_trans few inside, ?_, ?_⟩ <;>
        simp [JsonDecimal.fraction, afterFraction, no, hd, rest]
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
    extract_lets -underBinder +onlyGivenNames before
    refine cut (fun r : Std.Usize × alloc.vec.Vec Std.U8 => r.1.val ≤ raw.val.length ∧
        r.2.val = digits.val ++ JsonDecimal.fraction raw.val ∧ r.2.val.length ≤ r.1.val ∧
        raw.val.drop r.1.val = afterFraction raw.val) (total_iff.mpr fun _ => ?_)
      fun ⟨j, all⟩ ⟨inside', hall, few', rest'⟩ => ?_
    · obtain ⟨r, e, a, b, c, d⟩ := total (collect_from raw x digits (by grind) (by omega) (by omega)) trivial
      refine ⟨r, e, a, ?_, c, ?_⟩
      · simpa [JsonDecimal.fraction, here, after, hx] using b
      · simpa [afterFraction, here, after, hx] using d
    dsimp only at inside' hall few' rest'
    tidy
    extract_lets -underBinder +onlyGivenNames count
    have counts : count.val = all.val.length ∧ before.val = digits.val.length := by simp [count, before]
    have size : all.val.length = digits.val.length + (JsonDecimal.fraction raw.val).length := by simp [hall]
    have counted : count.val - before.val = (JsonDecimal.fraction raw.val).length := by omega
    have small : count.val < 2 ^ 40 := by omega
    refine cut (fun y : Std.Usize => y.val = count.val - before.val) (total_iff.mpr fun _ =>
      total (Triple.sub_spec _ _) (by omega)) fun y hy => ?_
    refine cut (fun z : Std.I64 => z.val = y.val) (total_iff.mpr fun _ =>
      ⟨_, rfl, signed_val _ (by omega)⟩) fun z hz => ?_
    exact every _ ⟨inside', by rw [hall, hd], Nat.le_trans few' inside', by simp only [hz, hy, counted], rest'⟩
  rintro ⟨i, digits, frac⟩ ⟨_, hd, few, hf, rest⟩
  tidy
  share exponent every : (fun e : Std.I64 => (e.val = JsonDecimal.exponent raw.val ∨
    (10000000 ≤ e.val ∧ 10000000 ≤ JsonDecimal.exponent raw.val) ∨
    (e.val ≤ -10000000 ∧ JsonDecimal.exponent raw.val ≤ -10000000)) ∧
    -100000000 < e.val ∧ e.val < 100000000) => (IntegerText raw.val width unsigned)
  · have noMark (no : begins exponentMark (afterFraction raw.val) = false) :
        ⦃⌜True⌝⦄ exponent ⟨0, by decide⟩ ⦃⇓ r => ⌜IntegerText raw.val width unsigned r⌝⦄ :=
      every _ ⟨.inl (by simp [JsonDecimal.exponent, no]), by simp, by simp⟩
    refine arms (fun more => ?_) fun none => noMark (rest ▸ begins_end _ (by grind))
    have more : i.val < raw.val.length := by grind
    refine cut (fun b => raw.val[i.val]? = some b) (by steps) fun mark atMark => ?_
    share marked everyMark : (fun b : Bool => b = exponentMark mark.val) => (IntegerText raw.val width unsigned)
    · split
      · exact everyMark _ (by simp [exponentMark])
      · exact everyMark _ (by simp [exponentMark])
      · rename_i not101 not69
        refine everyMark _ ?_
        have a : mark.val ≠ 101 := fun e => not101 (e ▸ mark.bound) (UScalar.val_inj e)
        have b : mark.val ≠ 69 := fun e => not69 (e ▸ mark.bound) (UScalar.val_inj e)
        simp [exponentMark, a, b]
    rintro b hb
    tidy
    have here : begins exponentMark (afterFraction raw.val) = b := by rw [← rest, begins_at _ atMark, hb]
    refine arms (fun yes => ?_) fun no => noMark (here.trans (by simpa using no))
    have after : past exponentMark (afterFraction raw.val) = raw.val.drop (i.val + 1) := by
      rw [← rest, past_yes atMark (hb ▸ yes)]
    refine cut (fun x : Std.Usize => x.val = i.val + 1) (by steps) fun x hx => ?_
    share from' everyFrom : (fun p : Std.Usize × Bool => p.1.val ≤ raw.val.length ∧ JsonDecimal.exponent raw.val =
      if p.2 then -(number (run (raw.val.drop p.1.val)) : Int) else (number (run (raw.val.drop p.1.val)) : Int)) =>
        (IntegerText raw.val width unsigned)
    · have written : JsonDecimal.exponent raw.val =
          if begins (· == 45) (raw.val.drop x.val) then
            -(number (run (past (· == 45) (raw.val.drop x.val))) : Int)
          else (number (run (past (· == 43) (raw.val.drop x.val))) : Int) := by
        rw [hx, ← after]
        simp only [JsonDecimal.exponent, here, yes, ite_true]
      have plain (l : Std.Usize) (le : l.val ≤ raw.val.length)
          (minus : begins (· == 45) (raw.val.drop x.val) = false)
          (plus : past (· == 43) (raw.val.drop x.val) = raw.val.drop l.val) :
          ⦃⌜True⌝⦄ from' (l, false) ⦃⇓ r => ⌜IntegerText raw.val width unsigned r⌝⦄ :=
        everyFrom _ ⟨le, by rw [written, minus, plus]; simp⟩
      refine arms (fun more' => ?_) fun none => ?_
      · have more' : x.val < raw.val.length := by grind
        refine cut (fun b => raw.val[x.val]? = some b) (by steps) fun sign' atSign => ?_
        refine arms (fun minus => ?_) fun noMinus => ?_
        · have v : sign'.val = 45 := congrArg UScalar.val minus
          refine cut (fun y : Std.Usize => y.val = x.val + 1) (by steps) fun y hy => ?_
          refine everyFrom _ ⟨by simp only [hy]; omega, ?_⟩
          rw [written, begins_at _ atSign, past_yes atSign (by simp [v])]
          simp [v, hy]
        · have v : sign'.val ≠ 45 := fun e => noMinus (UScalar.val_inj e)
          have minus : begins (· == 45) (raw.val.drop x.val) = false := by rw [begins_at _ atSign]; simp [v]
          share sized everySized : (fun l : Std.Usize => l.val ≤ raw.val.length ∧
            past (· == 43) (raw.val.drop x.val) = raw.val.drop l.val) => (IntegerText raw.val width unsigned)
          · refine arms (fun _ => ?_) fun out => absurd more' (by grind)
            refine arms (fun plus => ?_) fun noPlus => ?_
            · have v : sign'.val = 43 := congrArg UScalar.val plus
              refine cut (fun y : Std.Usize => y.val = x.val + 1) (by steps) fun y hy => ?_
              exact everySized _ ⟨by omega, by rw [past_yes atSign (by simp [v]), hy]⟩
            · have v : sign'.val ≠ 43 := fun e => noPlus (UScalar.val_inj e)
              exact everySized _ ⟨by omega, past_no atSign (by simp [v])⟩
          rintro l ⟨le, plus⟩
          exact plain l le minus plus
      · have none : raw.val.length ≤ x.val := by grind
        share sized everySized : (fun l : Std.Usize => l = x) => (IntegerText raw.val width unsigned)
        · exact arms (fun more' => absurd none (by grind)) fun _ => everySized _ rfl
        rintro l rfl
        exact plain l (by omega) (begins_end _ none) (past_end _ none)
    rintro ⟨j, negated⟩ ⟨inside', means⟩
    dsimp only at inside' means
    tidy
    refine cut _ (total_iff.mpr fun _ => total (exponent_exact raw j) ⟨by grind, inside'⟩) fun e he => ?_
    obtain ⟨e0, e1, near⟩ := he
    unfold Saturated at near
    refine arms (fun neg => ?_) fun pos => ?_
    · refine cut (fun z : Std.I64 => z.val = -e.val) (by steps) fun z hz => ?_
      exact every _ ⟨by rw [means, neg]; simp only [ite_true]; omega, by omega, by omega⟩
    · refine every _ ⟨?_, by omega, by omega⟩
      have plus : negated = false := by simpa using pos
      rw [means, plus]; simp only [Bool.false_eq_true, ite_false]; omega
  dsimp only at hd few hf rest
  rintro exp ⟨near, elo, ehi⟩
  tidy
  extract_lets -underBinder +onlyGivenNames ds
  have hds : ds.val = digits.val := rfl
  have allDigits : Digits digits.val := by
    rw [hd]
    intro b m
    rcases List.mem_append.mp m with m | m
    · exact run_digits _ b m
    · unfold JsonDecimal.fraction at m
      split at m
      · exact run_digits _ b m
      · simp at m
  refine cut _ (total_iff.mpr fun _ => total (leading_exact ds) (by grind)) fun a ha => ?_
  obtain ⟨aIn, front, stopA⟩ := ha
  extract_lets -underBinder +onlyGivenNames count
  have counted : count.val = digits.val.length := by simp [count]
  have fracFew : (JsonDecimal.fraction raw.val).length ≤ digits.val.length := by rw [hd]; simp
  have parts : Parts raw.val negative digits.val frac.val exp.val := ⟨sign, hd, hf, near, elo, ehi⟩
  refine arms (fun allZero => total_iff.mpr fun _ => ⟨_, rfl, ?_⟩) fun some => ?_
  · refine zero_word valid sign ?_
    unfold Magnitude
    rw [← hd, number_zeros fun b m => ?_]
    · simp
    · obtain ⟨k, valid, h⟩ := List.getElem_of_mem m
      exact front k b (by grind) (by rw [hds, ← h]; exact List.getElem?_eq_getElem _)
  have some : a.val < digits.val.length := by
    refine Nat.lt_of_le_of_ne (hds ▸ aIn) fun e => some (UScalar.val_inj (by omega))
  refine cut _ (total_iff.mpr fun _ => total (trailing_exact ds a) ⟨by grind, aIn⟩)
    fun b hb => ?_
  obtain ⟨ab, bIn, back, stopB⟩ := hb
  obtain ⟨proper, split, odd, big⟩ := significant allDigits ab bIn front stopA back stopB some
  generalize hS : number ((digits.val.take b.val).drop a.val) = coefficient at split odd big
  have few' : digits.val.length ≤ raw.val.length := few
  have ⟨lost, large, exact'⟩ := parts.magnitude short few' split odd (Nat.sub_le _ _)
  have hds : ds.val.length = digits.val.length := rfl
  extract_lets -underBinder +onlyGivenNames
  refine cut (fun x : Std.Usize => x.val = digits.val.length - b.val) (less _ _ (by omega) (by omega)) fun c hc => ?_
  refine cut (fun x : Std.I64 => x.val = c.val) (total_iff.mpr fun _ =>
    ⟨_, rfl, signed_val _ (by omega)⟩) fun z hz => ?_
  refine cut (fun x : Std.I64 => x.val = exp.val - frac.val) (total_iff.mpr fun _ =>
    total (isub_spec _ _) (by rw [i64_half]; omega)) fun d hd' => ?_
  refine cut (fun x : Std.I64 => x.val = d.val + z.val) (total_iff.mpr fun _ =>
    total (iadd_spec _ _) (by rw [i64_half]; omega)) fun scale hs => ?_
  refine cut (fun x : Std.Usize => x.val = b.val - a.val) (less _ _ (by omega) rfl) fun w hw => ?_
  refine cut (fun x : Std.I64 => x.val = w.val) (total_iff.mpr fun _ =>
    ⟨_, rfl, signed_val _ (by omega)⟩) fun wide hwide => ?_
  have scaleIs : scale.val = exp.val - frac.val + ((digits.val.length - b.val : Nat) : Int) := by omega
  rw [← scaleIs] at lost large exact'
  refine arms (fun below => total_iff.mpr fun _ => ⟨_, rfl, refused_large fun m mag => ?_⟩) fun above => ?_
  · exact absurd mag (lost below m)
  have above : 0 ≤ scale.val := Int.not_lt.mp above
  refine cut (fun x : Std.I64 => x.val = wide.val + scale.val) (total_iff.mpr fun _ =>
    total (iadd_spec _ _) (by rw [i64_half]; omega)) fun places hp => ?_
  refine arms (fun long => total_iff.mpr fun _ => ⟨_, rfl, refused_large fun m mag => ?_⟩) fun fits => ?_
  · have long : 20 < places.val := long
    have least := large above m mag
    have grow : 10 ^ (b.val - a.val - 1) * 10 ^ min scale.val.toNat 30 ≤ m :=
      Nat.le_trans (Nat.mul_le_mul_right _ big) least
    rw [← Nat.pow_add] at grow
    have : 10 ^ 20 ≤ 10 ^ (b.val - a.val - 1 + min scale.val.toNat 30) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have fits : places.val ≤ 20 := Int.not_lt.mp fits
  have mag := exact' above (by omega)
  have top : UScalarTy.U64.size = 18446744073709551616 := u64_size
  extract_lets -underBinder +onlyGivenNames
  refine cut (fun r => ProtoJson.NaturalWord coefficient r) (total_iff.mpr fun _ => ?_) fun r hr => ?_
  · obtain ⟨r, e, h⟩ := total (magnitude_exact ds a b) ⟨by grind, allDigits, ab, bIn⟩
    exact ⟨r, e, hS ▸ h⟩
  cases hr with
  | overflow outside =>
    exact total_iff.mpr fun _ => ⟨_, rfl, refused_range valid sign mag (too_large (Nat.le_trans (top ▸ outside)
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))))⟩
  | @fits word value =>
  refine cut (fun cf => cf = .Continue word) (total_iff.mpr fun _ => ⟨_, rfl, rfl⟩) fun cf hcf => ?_
  subst hcf
  tidy
  refine cut (fun x : Std.Usize => x.val = scale.val.toNat)
    (total_iff.mpr fun _ => ⟨_, rfl, unsigned_cast _ above⟩) fun power hpower => ?_
  refine cut _ (total_iff.mpr fun _ => total (ProtoJson.scale_magnitude_spec word power) trivial) fun r hr => ?_
  rw [value, hpower] at hr
  have some' : 0 < coefficient * 10 ^ scale.val.toNat :=
    Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
  generalize coefficient * 10 ^ scale.val.toNat = m at hr mag some'
  cases hr with
  | overflow outside =>
    exact total_iff.mpr fun _ => ⟨_, rfl, refused_range valid sign mag (too_large (top ▸ outside))⟩
  | @fits word value =>
  refine cut (fun cf => cf = .Continue word) (total_iff.mpr fun _ => ⟨_, rfl, rfl⟩) fun cf hcf => ?_
  subst hcf
  tidy
  have no (outside : ¬ InRange width unsigned (signedValue negative m)) :
      IntegerText raw.val width unsigned (.Err .Malformed) := refused_range valid sign mag outside
  have yes {out : Std.U64} (range : InRange width unsigned (signedValue negative m))
      (stored : (out.val : Int) = signedValue negative m % 2 ^ bits width) :
      IntegerText raw.val width unsigned (.Ok out) := .value (denotes valid sign mag) range stored
  subst value
  exact stored_exact some' no yes

end AuthzProof.JsonDecimal
