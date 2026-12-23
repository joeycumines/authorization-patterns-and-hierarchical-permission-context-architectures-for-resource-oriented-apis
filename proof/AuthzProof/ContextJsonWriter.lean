module
public import AuthzProof.ContextJsonText
public import AuthzProof.ContextJsonParts
public import AuthzProof.FencingIdentity
public import AuthzProof.PatternReads

/-! The ProtoJSON encoder's decimals, quoted strings and separated lists:
    exactly which bytes each appends, and what those bytes mean (§4.4). -/

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
open core.slice.iter (Iter)
set_option linter.deprecated.syntax false
set_option autoImplicit false

namespace AuthzProof.ContextJson
open Triple
open ContextProto (Adds Out bind_ok_iff extend_adds)
open ContextWire (Runs1 turns_total)
open JsonDecimal (number Denotes)
open JsonRules (Digit Space Whole Fraction Exponent)
open FreshnessComplete (digits_mean DecDigits DecimalBytesSpec digitByteFromMod decDigits_zero decDigits_pos decimalBytesSpec_zero
  decimalBytesSpec_pos decDigits_length_le)

theorem turn_once {σ : Type} {body : σ → Result (ControlFlow σ Out)} {fuel : Nat} {x : σ} {m : Result Out} {next : Out → σ}
    (h : body x = m >>= fun o => .ok (.cont (next o))) : iterate body (fuel + 1) x = (m >>= fun o => iterate body fuel (next o)) := by
  rw [iterate, h]; cases m <;> rfl

theorem Adds.congr {f g : Out → Result Out} {bs : Bytes} (h : Adds f bs) (same : ∀ out, g out = f out) : Adds g bs :=
  fun out r => by rw [same]; exact h out r

theorem Adds.spelled {f : Out → Result Out} {a b : Bytes} (h : Adds f a) (same : a = b) : Adds f b := same ▸ h

/-! ## Decimals -/

def decimal (v : Int) : Bytes := (if v < 0 then [⟨45, by decide⟩] else []) ++ DecimalBytesSpec v.natAbs

private theorem collected (mag : Std.U64) (few : mag.val < 10 ^ 12) :
    ∃ ds : Vec Std.U8, context.codec.push_i32_decimal_loop0 mag (Vec.new Std.U8) ⟨0, by decide⟩ = .ok ds ∧
      ds.val.reverse = DecDigits mag.val ∧ ds.val.length ≤ 12 := by
  have wide : 1000 < UScalarTy.Usize.size := by decide
  have u8 : UScalarTy.U8.size = 256 := by decide
  refine turns_total (body := fun s : Std.U64 × Vec Std.U8 × Std.Usize => context.codec.push_i32_decimal_loop0.body s.1 s.2.1 s.2.2)
    (fun s => s.2.2.val ≤ 12 ∧ s.2.1.val.length = s.2.2.val ∧ s.1.val < 10 ^ (12 - s.2.2.val) ∧ DecDigits s.1.val ++ s.2.1.val.reverse = DecDigits mag.val)
    (fun s => 12 - s.2.2.val) _ (fun s inv => ?_) _ ⟨by simp, by simp, by simpa using few, by simp⟩ (by change 12 - 0 < _ - 0; omega)
  obtain ⟨m, ds, i⟩ := s
  obtain ⟨low, same, small, whole⟩ := inv
  dsimp only at low same small whole ⊢
  simp only [context.codec.push_i32_decimal_loop0.body]
  by_cases z : m > (⟨0, by decide⟩ : Std.U64)
  · have pos : 0 < m.val := z
    have less : i.val < 12 := by
      refine Nat.lt_of_not_le fun h => ?_
      rw [show 12 - i.val = 0 by omega] at small; omega
    have go : i < (⟨12, by decide⟩ : Std.Usize) := less
    have rem : m % (⟨10, by decide⟩ : Std.U64) = Result.ok ⟨m.val % 10, by have := m.bound; omega⟩ := UScalar.mod_eq_ok_iff.mpr ⟨by decide, rfl⟩
    have quo : m / (⟨10, by decide⟩ : Std.U64) = Result.ok ⟨m.val / 10, by have := m.bound; omega⟩ := UScalar.div_eq_ok_iff.mpr ⟨by decide, rfl⟩
    have digit : (⟨48, by decide⟩ : Std.U8) + UScalar.cast .U8 (⟨m.val % 10, by have := m.bound; omega⟩ : Std.U64) = Result.ok (digitByteFromMod m.val) :=
      UScalar.add_eq_ok_iff.mpr (by rw [UScalar.cast_val_of_lt _ (by rw [u8]; change m.val % 10 < 256; omega)]; rfl)
    have next : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok ⟨i.val + 1, by omega⟩ := UScalar.add_eq_ok_iff.mpr rfl
    left
    refine ⟨_, by simp only [z, go, ↓reduceIte, rem, quo, lift, bind_ok, digit, next, alloc.vec.Vec.push_of_lt ds _ (show ds.val.length + 1 < _ by omega)]; rfl, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · change i.val + 1 ≤ 12; omega
    · change (ds.val ++ [_]).length = i.val + 1; simp [same]
    · change m.val / 10 < 10 ^ (12 - (i.val + 1))
      rw [show 12 - i.val = 12 - (i.val + 1) + 1 by omega, Nat.pow_succ] at small
      omega
    · change DecDigits (m.val / 10) ++ (ds.val ++ [digitByteFromMod m.val]).reverse = _
      rw [← whole, decDigits_pos (v := m.val) (by omega)]; simp
    · change 12 - (i.val + 1) < 12 - i.val; omega
  · have none : m.val = 0 := by have : ¬ 0 < m.val := z; omega
    right
    refine ⟨ds, by simp only [z, ↓reduceIte], ?_, by omega⟩
    rw [none, decDigits_zero] at whole; exact whole

private theorem emitted (ds : Vec Std.U8) (fuel n : Nat) (less : n < fuel) (i : Std.Usize) (at_ : i.val = n) (inside : n ≤ ds.val.length) :
    Adds (fun out => iterate (fun s : Out × Std.Usize => context.codec.push_i32_decimal_loop1.body ds s.1 s.2) fuel (out, i)) (ds.val.take n).reverse := by
  induction n generalizing fuel i with
  | zero =>
    obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    have stop : ¬ i > (⟨0, by decide⟩ : Std.Usize) := by change ¬ 0 < i.val; omega
    refine Adds.congr Adds.none fun out => ?_
    simp only [iterate, context.codec.push_i32_decimal_loop1.body, stop, ↓reduceIte]
  | succ n ih =>
    obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    have go : i > (⟨0, by decide⟩ : Std.Usize) := by change 0 < i.val; omega
    have less' : n < ds.val.length := by omega
    let j : Std.Usize := ⟨n, by have := ds.bound; omega⟩
    have back : i - (⟨1, by decide⟩ : Std.Usize) = Result.ok j := UScalar.sub_eq_ok_iff.mpr (by change n + 1 = i.val; omega)
    have read := SchemaRules.index_known (v := ds) (i := j) (x := ds.val[n]) (List.getElem?_eq_getElem less')
    refine Adds.congr (Adds.spelled ((push_adds ds.val[n]).seq (ih fuel (by omega) j rfl (by omega))) ?_) fun out => ?_
    · rw [List.take_add_one, List.getElem?_eq_getElem less', List.reverse_append]; rfl
    · exact turn_once (next := fun o => (o, j)) (by simp only [context.codec.push_i32_decimal_loop1.body, go, ↓reduceIte, back, bind_ok, read])

theorem decimal_adds (v : Std.I32) : Adds (fun out => context.codec.push_i32_decimal out v) (decimal v.val) := by
  have wide : 1000 < UScalarTy.Usize.size := by decide
  have i32 : IScalarTy.I32.half = 2147483648 := by decide
  have i64 : IScalarTy.I64.half = 9223372036854775808 := by decide
  have u64 : ((UScalarTy.U64.size : Nat) : Int) = 18446744073709551616 := by decide
  have bound := v.bound
  rw [i32] at bound
  obtain ⟨sign, mag, set, run⟩ : ∃ (sign : Bytes) (mag : Std.U64), (sign = (if v.val < 0 then [⟨45, by decide⟩] else []) ∧ mag.val = v.val.natAbs) ∧
      ∃ w, Adds w sign ∧ ∀ out, context.codec.push_i32_decimal out v = (w out >>= fun o =>
        if mag = (⟨0, by decide⟩ : Std.U64) then Vec.push o (⟨48, by decide⟩ : Std.U8)
        else context.codec.push_i32_decimal_loop0 mag (Vec.new Std.U8) (⟨0, by decide⟩ : Std.Usize) >>= fun ds =>
          context.codec.push_i32_decimal_loop1 o ds (Vec.len ds)) := by
    by_cases neg : v < (⟨0, by decide⟩ : Std.I32)
    · have n : v.val < 0 := neg
      have wider : (IScalar.cast .I64 v).val = v.val := IScalar.cast_val_of_in_range v (by omega)
      obtain ⟨o, less, e⟩ := total (JsonDigits.isub_spec (⟨0, by decide⟩ : Std.I64) (IScalar.cast .I64 v)) (by dsimp only; omega)
      dsimp only at e
      have turned := IScalar.hcast_val o .U64
      refine ⟨[⟨45, by decide⟩], IScalar.hcast .U64 o, ⟨by rw [ite_eq_left n], by rw [u64, e] at turned; omega⟩, _, push_adds _, fun out => ?_⟩
      simp only [context.codec.push_i32_decimal, neg, ↓reduceIte, lift, bind_ok, less]
    · have n : ¬ v.val < 0 := neg
      have turned := IScalar.hcast_val v .U64
      refine ⟨[], IScalar.hcast .U64 v, ⟨by rw [ite_eq_right n], by rw [u64] at turned; omega⟩, _, Adds.none, fun out => ?_⟩
      simp only [context.codec.push_i32_decimal, neg, ↓reduceIte, lift, bind_ok]
  obtain ⟨w, wrote, run⟩ := run
  refine Adds.congr ?_ run
  unfold decimal
  rw [← set.1, ← set.2]
  refine wrote.seq ?_
  by_cases z : mag = (⟨0, by decide⟩ : Std.U64)
  · subst z
    simp only [↓reduceIte, decimalBytesSpec_zero]; exact push_adds _
  · have nz : mag.val ≠ 0 := fun h => z (UScalar.val_inj h)
    obtain ⟨ds, got, same, few⟩ := collected mag (by have := set.2; omega)
    simp only [z, ↓reduceIte, got, bind_ok]
    rw [decimalBytesSpec_pos nz, ← same]
    have written := emitted ds (UScalarTy.Usize.size - (Vec.len ds).val) ds.val.length (by rw [alloc.vec.Vec.len_val]; omega) (Vec.len ds) (by simp) (Nat.le_refl _)
    rw [List.take_length] at written
    exact written

/-! ## Decimals read back -/

private theorem over_digits (ds rest : Bytes) (h : ∀ b ∈ ds, Digit b) (ends : ∀ b t, rest = b :: t → ¬ Digit b) :
    JsonRules.digits (ds ++ rest) = rest ∧ JsonDecimal.run (ds ++ rest) = ds := by
  induction ds with
  | nil =>
    cases rest with
    | nil => exact ⟨rfl, rfl⟩
    | cons b t =>
      have := ends b t rfl
      exact ⟨by simp [JsonRules.digits, this], by simp [JsonDecimal.run, this]⟩
  | cons d ds ih =>
    obtain ⟨a, b⟩ := ih fun x m => h x (by simp [m])
    have : Digit d := h d (by simp)
    exact ⟨by rw [JsonRules.digits] at a ⊢; simp only [List.cons_append, List.dropWhile_cons, this, decide_true, ↓reduceIte, a],
      by rw [JsonDecimal.run] at b ⊢; simp only [List.cons_append, List.takeWhile_cons, this, decide_true, ↓reduceIte, b]⟩

private theorem plain (n : Nat) : ∃ b t, DecimalBytesSpec n = b :: t ∧ (∀ x ∈ b :: t, Digit x) ∧ (b.val = 48 → t = []) ∧ number (b :: t) = n := by
  by_cases z : n = 0
  · subst z; exact ⟨_, _, decimalBytesSpec_zero, by decide, fun _ => rfl, by decide⟩
  · obtain ⟨value, digits, lead⟩ := digits_mean n
    obtain ⟨b, t, e, nz⟩ := lead z
    rw [decimalBytesSpec_pos z]
    rw [e] at digits value
    exact ⟨b, t, e, digits, fun h => (nz h).elim, value⟩

private theorem plain_whole (n : Nat) (rest : Bytes) (ends : Ends rest) : Whole (DecimalBytesSpec n ++ rest) rest := by
  obtain ⟨b, t, e, digits, zero, _⟩ := plain n
  have ends' : ∀ b t, rest = b :: t → ¬ Digit b := fun b t h => (ends b t h).1
  rw [e]
  by_cases z : b.val = 48
  · rw [zero z]; exact .zero z ends'
  · have := Whole.more (rest := t ++ rest) (digits b (by simp)) z
    rwa [(over_digits t rest (fun x m => digits x (by simp [m])) ends').1] at this

theorem decimal_number (v : Int) (rest : Bytes) (ends : Ends rest) : JsonRules.Number (decimal v ++ rest) rest := by
  refine ⟨_, _, _, ?_, plain_whole v.natAbs rest ends, .none fun b t h => (ends b t h).2.1, .none fun b t h => (ends b t h).2.2⟩
  unfold decimal
  split
  · exact .some rfl
  · obtain ⟨b, t, e, digits, _⟩ := plain v.natAbs
    refine .none fun c u h => ?_
    rw [List.nil_append, e] at h; cases h
    have : Digit b := digits b (by simp)
    unfold Digit at this; omega

theorem decimal_denotes (v : Int) : Denotes (decimal v) v := by
  have none : Ends [] := fun _ _ h => by cases h
  refine ⟨by simpa using decimal_number v [] none, v.natAbs, ?_, ?_⟩
  · obtain ⟨b, t, e, digits, _, value⟩ := plain v.natAbs
    have over := over_digits (b :: t) [] digits (fun _ _ h => by cases h)
    rw [List.append_nil] at over
    have unsigned : JsonDecimal.unsignedPart (decimal v) = b :: t := by
      unfold decimal JsonDecimal.unsignedPart
      rw [e]
      split
      · rfl
      · have : Digit b := digits b (by simp)
        have : (b.val == 45) = false := by unfold Digit at this; simp; omega
        simp [JsonDecimal.past, this]
    have whole : JsonDecimal.whole (decimal v) = b :: t := by rw [JsonDecimal.whole, unsigned, over.2]
    have after : JsonDecimal.afterWhole (decimal v) = [] := by rw [JsonDecimal.afterWhole, unsigned, over.1]
    have fraction : JsonDecimal.fraction (decimal v) = [] := by simp [JsonDecimal.fraction, after, JsonDecimal.begins]
    have tail : JsonDecimal.afterFraction (decimal v) = [] := by simp [JsonDecimal.afterFraction, after, JsonDecimal.begins]
    have exponent : JsonDecimal.exponent (decimal v) = 0 := by simp [JsonDecimal.exponent, tail, JsonDecimal.begins]
    simp [JsonDecimal.Magnitude, whole, fraction, exponent, value]
  · by_cases neg : v < 0
    · exact .inl ⟨⟨⟨45, by decide⟩, DecimalBytesSpec v.natAbs, by simp [decimal, neg], rfl⟩, by omega⟩
    · refine .inr ⟨?_, by omega⟩
      rintro ⟨b, t, e, minus⟩
      obtain ⟨c, u, e', digits, _⟩ := plain v.natAbs
      simp only [decimal, neg, ↓reduceIte, List.nil_append, e'] at e
      cases e
      have : Digit b := digits b (by simp)
      unfold Digit at this; omega

theorem decimal_length (v : Std.I32) : (decimal v.val).length ≤ 11 := by
  have bound := v.bound
  rw [show IScalarTy.I32.half = 2147483648 by decide] at bound
  have := decDigits_length_le v.val.natAbs 10 (by omega)
  by_cases z : v.val.natAbs = 0
  · rw [decimal, z, decimalBytesSpec_zero]; split <;> simp
  · rw [decimal, decimalBytesSpec_pos z]; split <;> simp <;> omega

/-- A 32-bit integer is written as a number node that denotes it. -/
theorem integer_spelled (v : Std.I32) : Spelled 0 (decimal v.val) fun doc i => ∃ n, At doc i n ∧ IntegerIs n v := by
  have wide : 1000 < UScalarTy.Usize.size := by decide
  have short := decimal_length v
  let raw : Vec Std.U8 := ⟨decimal v.val, by omega⟩
  obtain ⟨b, t, e, digits, _⟩ := plain v.val.natAbs
  have first : Digit b := digits b (by simp)
  have ascii : ∀ x ∈ decimal v.val, x.val < 128 := by
    intro x m
    rcases List.mem_append.mp m with s | s
    · split at s
      · cases List.mem_singleton.mp s; decide
      · cases s
    · rw [e] at s; have := digits x s; unfold Digit at this; omega
  have solid : ∃ b t, decimal v.val = b :: t ∧ ¬ Space b ∧ b.val ≠ 93 := by
    unfold decimal
    split
    · exact ⟨_, _, rfl, by decide, by decide⟩
    · refine ⟨b, t, by rw [e]; rfl, ?_, ?_⟩ <;> unfold Digit at first
      · unfold Space; omega
      · omega
  refine (leaf_spelled (v := .Number raw) solid (.of_ascii ascii) (fun rest ends => .number (raw := raw) (decimal_number v.val rest ends) rfl) (by simp)).imp
    fun doc i h => ⟨_, h, _, rfl, decimal_denotes v.val⟩

/-! ## Quoted text -/

def byte (n : Nat) : Std.U8 := ⟨n % 256, Nat.lt_of_lt_of_le (Nat.mod_lt n (by decide : 0 < 256)) (by decide)⟩
def escaped (b : Std.U8) : Bytes := (quotedByte b).map byte
def quoted (text : Bytes) : Bytes := (⟨34, by decide⟩ : Std.U8) :: (text.flatMap escaped ++ [⟨34, by decide⟩])

theorem escaped_same (b : Std.U8) : (escaped b).map UScalar.val = quotedByte b := by
  have bound : b.val < 256 := b.bound
  have small : ∀ n ∈ quotedByte b, n < 256 := by
    unfold quotedByte hexDigit
    intro n m
    repeat' split at m
    all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    all_goals omega
  rw [escaped, List.map_map]
  conv => rhs; rw [← List.map_id (quotedByte b)]
  exact List.map_congr_left fun n m => Nat.mod_eq_of_lt (small n m)

theorem quoted_written (text : Bytes) : Written text (text.flatMap escaped) := by
  induction text with
  | nil => rfl
  | cons b text ih => rw [Written] at ih ⊢; rw [List.flatMap_cons, List.flatMap_cons, List.map_append, escaped_same, ih]

theorem quoted_spelled {t : Str} (valid : Utf8Valid t.bytes.val) : Spelled 0 (quoted t.bytes.val) fun doc i => At doc i (.String t) :=
  string_spelled valid (quoted_written _)

/-- A loop over a slice that writes each element in turn. -/
theorem each_adds {α : Type} {body : Iter α × Out → Result (ControlFlow (Iter α × Out) Out)} {spell : α → Bytes}
    (stop : ∀ out, body (⟨[]⟩, out) = .ok (.done out))
    (turn : ∀ x xs, ∃ w, Adds w (spell x) ∧ ∀ out, body (⟨x :: xs⟩, out) = (w out >>= fun o => .ok (.cont (⟨xs⟩, o))))
    (items : List α) : Adds (fun out => loop body (⟨items⟩, out)) (items.flatMap spell) := by
  induction items with
  | nil =>
    refine Adds.congr Adds.none fun out => ?_
    change iterate body 1 _ = _
    simp only [iterate, stop]
  | cons x xs ih =>
    obtain ⟨w, wrote, turns⟩ := turn x xs
    refine Adds.congr (Adds.spelled (wrote.seq ih) (by simp)) fun out => ?_
    change iterate body (xs.length + 1 + 1) _ = _
    exact turn_once (next := fun o => ((⟨xs⟩ : Iter α), o)) (turns out)

private theorem nibble (n : Std.U8) (small : n.val < 16) : json.hex_nibble n = .ok (byte (hexDigit n.val)) := by
  have u8 : UScalarTy.U8.size = 256 := by decide
  unfold json.hex_nibble hexDigit
  by_cases h : n.val < 10
  · have g : n < (⟨10, by decide⟩ : Std.U8) := h
    simp only [g, h, ↓reduceIte]
    exact UScalar.add_eq_ok_iff.mpr (by change (48 + n.val) % 256 = 48 + n.val; omega)
  · have g : ¬ n < (⟨10, by decide⟩ : Std.U8) := h
    have less : n - (⟨10, by decide⟩ : Std.U8) = Result.ok ⟨n.val - 10, by omega⟩ := UScalar.sub_eq_ok_iff.mpr (by change n.val - 10 + 10 = n.val; omega)
    simp only [g, h, ↓reduceIte, less, bind_ok]
    exact UScalar.add_eq_ok_iff.mpr (by change (87 + n.val) % 256 = 97 + (n.val - 10); omega)

private theorem byte_adds (b : Std.U8) (rest : List Std.U8) : ∃ w, Adds w (escaped b) ∧
    ∀ out : Out, json.push_json_string_loop.body (⟨b :: rest⟩ : Iter Std.U8) out = (w out >>= fun o => .ok (.cont (⟨rest⟩, o))) := by
  have u8 : UScalarTy.U8.size = 256 := by decide
  have bound := b.bound
  by_cases special : b.val = 34 ∨ b.val = 92 ∨ b.val = 8 ∨ b.val = 12 ∨ b.val = 10 ∨ b.val = 13 ∨ b.val = 9
  · rcases special with h | h | h | h | h | h | h
    · cases UScalar.val_inj (b := ⟨34, by decide⟩) h
      exact ⟨_, extend_adds (Array.to_slice (Array.make ⟨2, by decide⟩ [⟨92, by decide⟩, ⟨34, by decide⟩])), fun _ => rfl⟩
    · cases UScalar.val_inj (b := ⟨92, by decide⟩) h
      exact ⟨_, extend_adds (Array.to_slice (Array.make ⟨2, by decide⟩ [⟨92, by decide⟩, ⟨92, by decide⟩])), fun _ => rfl⟩
    · cases UScalar.val_inj (b := ⟨8, by decide⟩) h
      exact ⟨_, extend_adds (Array.to_slice (Array.make ⟨2, by decide⟩ [⟨92, by decide⟩, ⟨98, by decide⟩])), fun _ => rfl⟩
    · cases UScalar.val_inj (b := ⟨12, by decide⟩) h
      exact ⟨_, extend_adds (Array.to_slice (Array.make ⟨2, by decide⟩ [⟨92, by decide⟩, ⟨102, by decide⟩])), fun _ => rfl⟩
    · cases UScalar.val_inj (b := ⟨10, by decide⟩) h
      exact ⟨_, extend_adds (Array.to_slice (Array.make ⟨2, by decide⟩ [⟨92, by decide⟩, ⟨110, by decide⟩])), fun _ => rfl⟩
    · cases UScalar.val_inj (b := ⟨13, by decide⟩) h
      exact ⟨_, extend_adds (Array.to_slice (Array.make ⟨2, by decide⟩ [⟨92, by decide⟩, ⟨114, by decide⟩])), fun _ => rfl⟩
    · cases UScalar.val_inj (b := ⟨9, by decide⟩) h
      exact ⟨_, extend_adds (Array.to_slice (Array.make ⟨2, by decide⟩ [⟨92, by decide⟩, ⟨116, by decide⟩])), fun _ => rfl⟩
  · have low : (⟨0, by decide⟩ : Std.U8) ≤ b := Nat.zero_le _
    by_cases control : b.val < 32
    · have go : b ≤ (⟨31, by decide⟩ : Std.U8) := by change b.val ≤ 31; omega
      have quo : b / (⟨16, by decide⟩ : Std.U8) = Result.ok ⟨b.val / 16, by omega⟩ := UScalar.div_eq_ok_iff.mpr ⟨by decide, rfl⟩
      have rem : b % (⟨16, by decide⟩ : Std.U8) = Result.ok ⟨b.val % 16, by omega⟩ := UScalar.mod_eq_ok_iff.mpr ⟨by decide, rfl⟩
      have a := nibble ⟨b.val / 16, by omega⟩ (by change b.val / 16 < 16; omega)
      have c := nibble ⟨b.val % 16, by omega⟩ (by change b.val % 16 < 16; omega)
      dsimp only at a c
      have form : escaped b = [⟨92, by decide⟩, ⟨117, by decide⟩, ⟨48, by decide⟩, ⟨48, by decide⟩] ++ ([byte (hexDigit (b.val / 16))] ++ [byte (hexDigit (b.val % 16))]) := by
        unfold escaped quotedByte
        repeat rw [ite_eq_right (by omega)]
        rw [ite_eq_left control]; rfl
      refine ⟨_, Adds.spelled ((extend_adds (Array.to_slice (Array.make ⟨4, by decide⟩ [⟨92, by decide⟩, ⟨117, by decide⟩, ⟨48, by decide⟩, ⟨48, by decide⟩]))).seq
        ((push_adds (byte (hexDigit (b.val / 16)))).seq (push_adds (byte (hexDigit (b.val % 16)))))) form.symm, fun out => ?_⟩
      simp only [json.push_json_string_loop.body, core.slice.iter.IteratorSliceIter.next, bind_ok, lift]
      split
      any_goals (exfalso; dsimp only at special; omega)
      simp only [low, go, ↓reduceIte, quo, rem, a, c, bind_ok, bind_assoc]
    · have go : ¬ b ≤ (⟨31, by decide⟩ : Std.U8) := by change ¬ b.val ≤ 31; omega
      have form : escaped b = [b] := by
        unfold escaped quotedByte
        repeat rw [ite_eq_right (by omega)]
        exact congrArg (fun x => [x]) (UScalar.val_inj (Nat.mod_eq_of_lt (by omega)))
      refine ⟨_, Adds.spelled (push_adds b) form.symm, fun out => ?_⟩
      simp only [json.push_json_string_loop.body, core.slice.iter.IteratorSliceIter.next, bind_ok]
      split
      any_goals (exfalso; dsimp only at special; omega)
      simp only [low, go, ↓reduceIte]

theorem quoted_adds (text : Slice Std.U8) : Adds (fun out => json.push_json_string out text) (quoted text.val) := by
  have inner : Adds (fun out => json.push_json_string_loop ⟨text.val⟩ out) (text.val.flatMap escaped) :=
    each_adds (body := fun s => json.push_json_string_loop.body s.1 s.2) (fun _ => rfl) (fun b rest => byte_adds b rest) _
  exact (push_adds ⟨34, by decide⟩).seq (inner.seq (push_adds ⟨34, by decide⟩))

/-! ## Separated lists -/

/-- A counted loop that writes a comma before every element but the first. -/
theorem commas_adds {α : Type} {body : Out × Std.Usize → Result (ControlFlow (Out × Std.Usize) Out)} {spell : α → Bytes} (xs : List α)
    (bound : xs.length < UScalarTy.Usize.size)
    (stop : ∀ out (i : Std.Usize), xs.length ≤ i.val → body (out, i) = .ok (.done out))
    (turn : ∀ (i : Std.Usize) x, xs[i.val]? = some x → ∃ w, Adds w (spell x) ∧ ∀ out, body (out, i) =
      ((if i != (⟨0, by decide⟩ : Std.Usize) then Vec.push out (⟨44, by decide⟩ : Std.U8) else .ok out) >>= fun o => w o >>= fun p =>
        (i + (⟨1, by decide⟩ : Std.Usize)) >>= fun j => .ok (.cont (p, j)))) :
    Adds (fun out => loop body (out, ⟨0, by decide⟩)) (commas (xs.map spell)) := by
  have later : ∀ (n fuel : Nat) (i : Std.Usize), xs.length - i.val = n → n < fuel → 0 < i.val →
      Adds (fun out => iterate body fuel (out, i)) (behind ((xs.drop i.val).map spell)) := by
    intro n
    induction n with
    | zero =>
      intro fuel i left less _
      obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
      rw [List.drop_eq_nil_of_le (by omega)]
      refine Adds.congr Adds.none fun out => ?_
      rw [iterate, stop out i (by omega)]
    | succ n ih =>
      intro fuel i left less pos
      obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
      have inside : i.val < xs.length := by omega
      obtain ⟨w, wrote, turns⟩ := turn i xs[i.val] (List.getElem?_eq_getElem inside)
      have next : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok ⟨i.val + 1, by omega⟩ := UScalar.add_eq_ok_iff.mpr rfl
      have away : (i != (⟨0, by decide⟩ : Std.Usize)) = true := bne_iff_ne.mpr fun h => by rw [h] at pos; exact absurd pos (by decide)
      rw [List.drop_eq_getElem_cons inside, List.map_cons]
      refine Adds.congr (Adds.spelled ((push_adds comma).seq (wrote.seq (ih fuel ⟨i.val + 1, by omega⟩ (by change xs.length - (i.val + 1) = n; omega) (by omega) (by change 0 < i.val + 1; omega))))
        rfl) fun out => ?_
      rw [← bind_assoc]
      exact turn_once (σ := Out × Std.Usize) (next := fun o => (o, ⟨i.val + 1, by omega⟩)) (by rw [turns]; simp only [away, ↓reduceIte, next, bind_ok, bind_assoc]; rfl)
  have start : LoopBound.steps ((Vec.new Std.U8, ⟨0, by decide⟩) : Out × Std.Usize) = UScalarTy.Usize.size := rfl
  obtain ⟨fuel, more⟩ : ∃ k, UScalarTy.Usize.size = k + 1 := ⟨UScalarTy.Usize.size - 1, by omega⟩
  have unroll : ∀ out, loop body (out, ⟨0, by decide⟩) = iterate body (fuel + 1) (out, ⟨0, by decide⟩) := fun out => by
    rw [← more]; rfl
  refine Adds.congr ?_ unroll
  cases xs with
  | nil =>
    refine Adds.congr Adds.none fun out => ?_
    rw [iterate, stop out _ (by simp)]
  | cons x xs =>
    obtain ⟨w, wrote, turns⟩ := turn ⟨0, by decide⟩ x rfl
    have next : (⟨0, by decide⟩ : Std.Usize) + (⟨1, by decide⟩ : Std.Usize) = Result.ok ⟨1, by decide⟩ := UScalar.add_eq_ok_iff.mpr rfl
    refine Adds.congr (wrote.seq (later xs.length fuel ⟨1, by decide⟩ (by simp) (by simp at bound; omega) (by decide))) fun out => ?_
    exact turn_once (σ := Out × Std.Usize) (next := fun o => (o, ⟨1, by decide⟩)) (by
      rw [turns]; simp only [show ((⟨0, by decide⟩ : Std.Usize) != ⟨0, by decide⟩) = false by decide, Bool.false_eq_true, ↓reduceIte, next, bind_ok])

end AuthzProof.ContextJson
