module
public import AuthzProof.Triple
public import AuthzProof.JsonScanNumber

/-! Reading digits and base64 from JSON returns on every input, within every width. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do

set_option linter.deprecated.syntax false

namespace AuthzProof.JsonDigits
open Triple

abbrev Short (bytes : Slice Std.U8) : Prop :=
  bytes.val.length + 16 < UScalarTy.Usize.size

/-- Prove a step, then everything after it from what that step guarantees. -/
theorem cut {α β : Type} {x : Aeneas.Bounded.Result α} {f : α → Aeneas.Bounded.Result β} {R : β → Prop}
    (Q : α → Prop) (one : ⦃⌜True⌝⦄ x ⦃⇓ a => ⌜Q a⌝⦄)
    (rest : ∀ a, Q a → ⦃⌜True⌝⦄ f a ⦃⇓ b => ⌜R b⌝⦄) : ⦃⌜True⌝⦄ (x >>= f) ⦃⇓ b => ⌜R b⌝⦄ :=
  total_iff.mpr fun _ => by
    obtain ⟨a, rfl, q⟩ := total one trivial
    exact total (rest a q) trivial

/-- Prove both arms of a test, each knowing its outcome. -/
theorem arms {β : Type} {c : Prop} [Decidable c] {a b : Aeneas.Bounded.Result β} {R : β → Prop}
    (yes : c → ⦃⌜True⌝⦄ a ⦃⇓ r => ⌜R r⌝⦄) (no : ¬c → ⦃⌜True⌝⦄ b ⦃⇓ r => ⌜R r⌝⦄) :
    ⦃⌜True⌝⦄ (if c then a else b) ⦃⇓ r => ⌜R r⌝⦄ := by
  by_cases h : c
  · rw [ite_eq_left h]; exact yes h
  · rw [ite_eq_right h]; exact no h

/-! ## Signed arithmetic -/

variable {t : IScalarTy}

@[spec] theorem iadd_spec (a b : IScalar t) :
    ⦃⌜-t.half ≤ a.val + b.val ∧ a.val + b.val < t.half⌝⦄ (a + b : Aeneas.Bounded.Result (IScalar t))
    ⦃⇓ c => ⌜c.val = a.val + b.val⌝⦄ :=
  total_iff.mpr fun h => ⟨_, IScalar.add_of_in_range a b h, rfl⟩

@[spec] theorem isub_spec (a b : IScalar t) :
    ⦃⌜-t.half ≤ a.val - b.val ∧ a.val - b.val < t.half⌝⦄ (a - b : Aeneas.Bounded.Result (IScalar t))
    ⦃⇓ c => ⌜c.val = a.val - b.val⌝⦄ :=
  total_iff.mpr fun h => ⟨_, IScalar.sub_of_in_range a b h, rfl⟩

@[spec] theorem imul_spec (a b : IScalar t) :
    ⦃⌜-t.half ≤ a.val * b.val ∧ a.val * b.val < t.half⌝⦄ (a * b : Aeneas.Bounded.Result (IScalar t))
    ⦃⇓ c => ⌜c.val = a.val * b.val⌝⦄ :=
  total_iff.mpr fun h => ⟨_, IScalar.mul_of_in_range a b h, rfl⟩

@[spec] theorem idiv_spec (a b : IScalar t) :
    ⦃⌜0 < b.val⌝⦄ (a / b : Aeneas.Bounded.Result (IScalar t))
    ⦃⇓ c => ⌜c.val = a.val.tdiv b.val ∧ (0 ≤ a.val → c.val = a.val / b.val)⌝⦄ :=
  total_iff.mpr fun h => ⟨_, IScalar.div_of_valid a b (by omega) (by omega), rfl,
    fun n => Int.tdiv_eq_ediv_of_nonneg n⟩

@[spec] theorem imod_spec (a b : IScalar t) :
    ⦃⌜0 < b.val⌝⦄ (a % b : Aeneas.Bounded.Result (IScalar t))
    ⦃⇓ c => ⌜c.val = a.val.tmod b.val⌝⦄ :=
  total_iff.mpr fun h => ⟨_, IScalar.mod_of_valid a b (by omega) (by omega), rfl⟩

@[grind =] theorem i64_half : IScalarTy.I64.half = 9223372036854775808 := by decide
@[grind =] theorem usize_size : UScalarTy.Usize.size = 18446744073709551616 := by decide
@[grind =] theorem u64_size : UScalarTy.U64.size = 18446744073709551616 := by decide
@[grind =] theorem u32_size : UScalarTy.U32.size = 4294967296 := by decide
@[grind =] theorem u8_size : UScalarTy.U8.size = 256 := by decide
@[grind =] theorem u64_max : core.num.U64.MAX.val = 18446744073709551615 := by decide
@[grind =] theorem u32_max : core.num.U32.MAX.val = 4294967295 := by decide
@[grind =] theorem ilt_iff (a b : IScalar t) : a < b ↔ a.val < b.val := Iff.rfl
@[grind =] theorem ile_iff (a b : IScalar t) : a ≤ b ↔ a.val ≤ b.val := Iff.rfl
@[grind =] theorem igt_iff (a b : IScalar t) : a > b ↔ b.val < a.val := Iff.rfl
@[grind =] theorem cast_eq {s : UScalarTy} (x : UScalar s) (u : UScalarTy) :
    (UScalar.cast u x).val = x.val % u.size := UScalar.cast_val x u
/-- An unsigned value below the signed limit keeps its value when made signed. -/
theorem signed_val {s : UScalarTy} (x : UScalar s) (h : x.val < 9223372036854775808) :
    (UScalar.hcast .I64 x).val = x.val := by
  have := UScalar.hcast_val_of_lt (t := .I64) x (by rw [i64_half]; omega)
  simpa using this

/-- Walk the steps, then settle what they ask. -/
macro "steps" : tactic => `(tactic| (mvcgen -trivial; all_goals grind [signed_val]))

/-- Reduce matches and projections, but keep shared continuations shared. -/
macro "tidy" : tactic =>
  `(tactic| simp (config := { zeta := false, zetaHave := false, failIfUnchanged := false }) only [])

/-- Name a shared continuation and say what it may assume. The first goal uses that fact
    for the code before it, and the second proves it, once. -/
macro "join " k:ident every:ident " : " q:term : tactic => `(tactic| (
  extract_lets -underBinder +onlyGivenNames $k:ident
  refine (fun ($every : ∀ a, ($q) a → ⦃⌜True⌝⦄ $k a ⦃⇓ _ => ⌜True⌝⦄) => ?_ : _ → _) ?_
  (focus clear_value $k:ident)
  (rotate_left; simp (config := { zeta := false, zetaHave := false }) only [$k:ident]; rotate_left)))

/-! ## Digits -/

/-- Every byte is an ASCII digit. -/
def Digits (l : List Std.U8) : Prop := ∀ x ∈ l, 48 ≤ x.val ∧ x.val ≤ 57

theorem Digits.at {l : List Std.U8} (h : Digits l) {i : Nat} {x} (e : l[i]? = some x) :
    48 ≤ x.val ∧ x.val ≤ 57 := h x (List.mem_of_getElem? e)

theorem Digits.of_all {l : List Std.U8} (h : l.all (fun x => 48 ≤ x.val && x.val ≤ 57) = true) :
    Digits l := by simpa [Digits] using h

theorem Digits.push {l : List Std.U8} (h : Digits l) {x : Std.U8} (a : 48 ≤ x.val) (b : x.val ≤ 57) :
    Digits (l ++ [x]) := by
  intro y hy; rcases List.mem_append.mp hy with hy | hy
  · exact h y hy
  · exact (List.mem_singleton.mp hy) ▸ ⟨a, b⟩

@[spec] theorem collect_digits_spec (raw : Slice Std.U8) (start : Std.Usize) (digits : alloc.vec.Vec Std.U8) :
    ⦃⌜Short raw ∧ start.val ≤ raw.val.length ∧ digits.val.length ≤ start.val ∧ Digits digits.val⌝⦄
    json.scalar.collect_digits raw start digits
    ⦃⇓ r => ⌜start.val ≤ r.1.val ∧ r.1.val ≤ raw.val.length ∧ Digits r.2.val ∧
      digits.val.length ≤ r.2.val.length ∧ r.2.val.length ≤ r.1.val⌝⦄ := by
  refine total_iff.mpr fun ⟨short, le, few, all⟩ => total (P := True) ?_ trivial
  exact loop_total (body := fun (s : Std.Usize × alloc.vec.Vec Std.U8) =>
      json.scalar.collect_digits_loop.body raw s.1 s.2)
    (fun s => start.val ≤ s.1.val ∧ s.1.val ≤ raw.val.length ∧ Digits s.2.val ∧
      digits.val.length ≤ s.2.val.length ∧ s.2.val.length ≤ s.1.val)
    (fun s => raw.val.length - s.1.val) _
    (by
      rintro ⟨i, out⟩ ⟨_, _, all, _, _⟩
      dsimp only at *
      unfold json.scalar.collect_digits_loop.body
      mvcgen <;> grind [Digits.push])
    (start, digits) ⟨Nat.le_refl _, le, all, Nat.le_refl _, few⟩ (by simp only [LoopBound.steps]; grind)

@[spec] theorem scan_exponent_spec (raw : Slice Std.U8) (start : Std.Usize) :
    ⦃⌜Short raw ∧ start.val ≤ raw.val.length⌝⦄ json.scalar.scan_exponent raw start
    ⦃⇓ r => ⌜0 ≤ r.val ∧ r.val < 100000000⌝⦄ := by
  refine total_iff.mpr fun ⟨short, le⟩ => total (P := True) ?_ trivial
  exact loop_total (body := fun (s : Std.Usize × Std.I64) =>
      json.scalar.scan_exponent_loop.body raw s.1 s.2)
    (fun s => s.1.val ≤ raw.val.length ∧ 0 ≤ s.2.val ∧ s.2.val < 100000000)
    (fun s => raw.val.length - s.1.val) _
    (by
      rintro ⟨i, e⟩ ⟨_, _, _⟩
      dsimp only at *
      unfold json.scalar.scan_exponent_loop.body json.scalar.max_exponent
      mvcgen <;> grind [signed_val])
    (start, ⟨0, by decide⟩) ⟨le, by simp, by simp⟩ (by simp only [LoopBound.steps]; grind)

@[spec] theorem trim_leading_zeros_spec (digits : Slice Std.U8) :
    ⦃⌜Short digits⌝⦄ json.scalar.trim_leading_zeros digits ⦃⇓ r => ⌜r.val ≤ digits.val.length⌝⦄ := by
  refine total_iff.mpr fun short => total (P := True) ?_ trivial
  exact loop_total (body := fun i => json.scalar.trim_leading_zeros_loop.body digits i)
    (fun i => i.val ≤ digits.val.length) (fun i => digits.val.length - i.val) _
    (by
      intro i inv
      unfold json.scalar.trim_leading_zeros_loop.body
      mvcgen <;> grind)
    ⟨0, by decide⟩ (Nat.zero_le _) (by simp only [LoopBound.steps]; grind)

@[spec] theorem trim_trailing_zeros_spec (digits : Slice Std.U8) (first : Std.Usize) :
    ⦃⌜digits.val.length < 2 ^ 40 ∧ first.val ≤ digits.val.length⌝⦄
    json.scalar.trim_trailing_zeros digits first
    ⦃⇓ r => ⌜first.val ≤ r.val ∧ r.val ≤ digits.val.length⌝⦄ := by
  refine total_iff.mpr fun ⟨short, le⟩ => total (P := True) ?_ trivial
  exact loop_total (body := fun i => json.scalar.trim_trailing_zeros_loop.body digits first i)
    (fun i => first.val ≤ i.val ∧ i.val ≤ digits.val.length) (fun i => i.val) _
    (by
      intro i inv
      unfold json.scalar.trim_trailing_zeros_loop.body
      mvcgen <;> grind)
    digits.len ⟨by simpa using le, by simp⟩ (by simp only [LoopBound.steps]; grind)

@[spec] theorem parse_magnitude_spec (digits : Slice Std.U8) (first last : Std.Usize) :
    ⦃⌜Short digits ∧ Digits digits.val ∧ first.val ≤ last.val ∧ last.val ≤ digits.val.length⌝⦄
    json.scalar.parse_magnitude digits first last ⦃⇓ _ => ⌜True⌝⦄ := by
  refine total_iff.mpr fun ⟨short, all, le, room⟩ => total (P := True) ?_ trivial
  exact loop_total (body := fun (s : Std.U64 × Std.Usize) =>
      json.scalar.parse_magnitude_loop.body digits last s.1 s.2)
    (fun s => s.2.val ≤ last.val) (fun s => last.val - s.2.val) _
    (by
      rintro ⟨m, i⟩ inv
      have digit : ∀ (i : Nat) x, digits.val[i]? = some x → 48 ≤ x.val ∧ x.val ≤ 57 := fun _ _ => all.at
      dsimp only at *
      unfold json.scalar.parse_magnitude_loop.body
      mvcgen <;> grind)
    (⟨0, by decide⟩, first) le (by simp only [LoopBound.steps]; grind)

@[spec] theorem scale_magnitude_spec (mag : Std.U64) (scale : Std.Usize) :
    ⦃⌜True⌝⦄ json.scalar.scale_magnitude mag scale ⦃⇓ _ => ⌜True⌝⦄ :=
  loop_total (body := fun (s : Std.U64 × Std.Usize) =>
      json.scalar.scale_magnitude_loop.body scale s.1 s.2)
    (fun s => s.2.val ≤ scale.val) (fun s => scale.val - s.2.val) _
    (by
      rintro ⟨m, i⟩ inv
      have := scale.bound
      dsimp only at *
      unfold json.scalar.scale_magnitude_loop.body
      mvcgen <;> grind)
    (mag, ⟨0, by decide⟩) (Nat.zero_le _)
    (by have := scale.bound; simp only [LoopBound.steps]; grind)

@[spec] theorem scan_number_total (bytes : Slice Std.U8) (start : Std.Usize) :
    ⦃⌜start.val ≤ bytes.val.length⌝⦄ json.scan_number bytes start
    ⦃⇓ r => ⌜∀ p, r = .Ok p → start.val < p.val ∧ p.val ≤ bytes.val.length⌝⦄ :=
  total_iff.mpr fun h => JsonScanNumber.scan_number_spec bytes start h

/-! ## Base64 -/

@[spec] theorem b64_val_spec (b) :
    ⦃⌜True⌝⦄ request.json.b64_val b ⦃⇓ r => ⌜r.elim True (·.1.val < 64)⌝⦄ := by
  unfold request.json.b64_val
  mvcgen <;> (try simp only [Option.elim]) <;> grind

/-- Every entry is a base64 digit's value. -/
def Sextets (l : List Std.U8) : Prop := ∀ x ∈ l, x.val < 64

theorem Sextets.at {l : List Std.U8} (h : Sextets l) {i : Nat} {x} (e : l[i]? = some x) :
    x.val < 64 := h x (List.mem_of_getElem? e)

theorem Sextets.push {l : List Std.U8} (h : Sextets l) {x : Std.U8} (a : x.val < 64) :
    Sextets (l ++ [x]) := by
  intro y hy; rcases List.mem_append.mp hy with hy | hy
  · exact h y hy
  · exact (List.mem_singleton.mp hy) ▸ a

@[spec] theorem base64_pad_spec (input : Slice Std.U8) (len : Std.Usize) :
    ⦃⌜input.val.length < 2 ^ 40 ∧ len.val = input.val.length⌝⦄
    request.json.decode_base64_loop0 input len ⟨0, by decide⟩
    ⦃⇓ r => ⌜r.1.val ≤ input.val.length⌝⦄ := by
  refine total_iff.mpr fun ⟨short, eq⟩ => total (P := True) ?_ trivial
  exact loop_total (body := fun (s : Std.Usize × Std.Usize) =>
      request.json.decode_base64_loop0.body input s.1 s.2)
    (fun s => s.1.val + s.2.val ≤ input.val.length) (fun s => s.1.val) _
    (by
      rintro ⟨i, pad⟩ inv
      dsimp only at *
      unfold request.json.decode_base64_loop0.body
      mvcgen <;> grind)
    (len, ⟨0, by decide⟩) (by simp; omega) (by simp only [LoopBound.steps]; grind)

/-- Four digits at a time, each group gives three bytes. -/
theorem base64_groups (vals : alloc.vec.Vec Std.U8) (short : vals.val.length < 2 ^ 40)
    (all : Sextets vals.val) (body) (same : body = request.json.decode_base64_loop1_loop0.body vals) :
    ⦃⌜True⌝⦄ loop (fun (s : alloc.vec.Vec Std.U8 × Std.Usize) => body s.1 s.2)
      (alloc.vec.Vec.new Std.U8, (⟨0, by decide⟩ : Std.Usize))
    ⦃⇓ r => ⌜r.2.val ≤ vals.val.length ∧ r.1.val.length ≤ r.2.val⌝⦄ := by
  subst same
  have sextet : ∀ (i : Nat) x, vals.val[i]? = some x → x.val < 64 := fun _ _ => all.at
  exact loop_total
    (fun (s : alloc.vec.Vec Std.U8 × Std.Usize) => s.2.val ≤ vals.val.length ∧ s.1.val.length ≤ s.2.val)
    (fun s => vals.val.length - s.2.val) _
    (by
      rintro ⟨out, j⟩ inv
      dsimp only at *
      unfold request.json.decode_base64_loop1_loop0.body
      mvcgen <;> grind)
    (alloc.vec.Vec.new Std.U8, ⟨0, by decide⟩) (by simp) (by simp only [LoopBound.steps]; grind)

@[spec] theorem base64_groups1 (vals : alloc.vec.Vec Std.U8) :
    ⦃⌜vals.val.length < 2 ^ 40 ∧ Sextets vals.val⌝⦄
    request.json.decode_base64_loop1_loop0 vals (alloc.vec.Vec.new Std.U8) ⟨0, by decide⟩
    ⦃⇓ r => ⌜r.2.val ≤ vals.val.length ∧ r.1.val.length ≤ r.2.val⌝⦄ :=
  total_iff.mpr fun h => total (base64_groups vals h.1 h.2 _ rfl) trivial

@[spec] theorem base64_groups2 (vals : alloc.vec.Vec Std.U8) :
    ⦃⌜vals.val.length < 2 ^ 40 ∧ Sextets vals.val⌝⦄
    request.json.decode_base64_loop2_loop0 vals (alloc.vec.Vec.new Std.U8) ⟨0, by decide⟩
    ⦃⇓ r => ⌜r.2.val ≤ vals.val.length ∧ r.1.val.length ≤ r.2.val⌝⦄ :=
  total_iff.mpr fun h => total (base64_groups vals h.1 h.2 _ (by
    funext out j
    unfold request.json.decode_base64_loop1_loop0.body request.json.decode_base64_loop2_loop0.body
    rfl)) trivial

theorem base64_digits (input : Slice Std.U8) (len : Std.Usize) (short : input.val.length < 2 ^ 40)
    (le : len.val ≤ input.val.length) (body)
    (same : body = request.json.decode_base64_loop1.body input len) :
    ⦃⌜True⌝⦄ loop (fun (s : Bool × Bool × alloc.vec.Vec Std.U8 × Std.Usize) =>
        body s.1 s.2.1 s.2.2.1 s.2.2.2) (false, false, alloc.vec.Vec.new Std.U8, (⟨0, by decide⟩ : Std.Usize))
    ⦃⇓ r => ⌜∀ v, r = .Ok v → v.val.length ≤ input.val.length⌝⦄ := by
  subst same
  exact loop_total
    (fun (s : Bool × Bool × alloc.vec.Vec Std.U8 × Std.Usize) => s.2.2.2.val ≤ len.val ∧ s.2.2.1.val.length = s.2.2.2.val ∧ Sextets s.2.2.1.val)
    (fun s => len.val - s.2.2.2.val) _
    (by
      rintro ⟨a, b, vals, i⟩ ⟨_, _, all⟩
      have sextet : ∀ (i : Nat) x, vals.val[i]? = some x → x.val < 64 := fun _ _ => all.at
      dsimp only at *
      unfold request.json.decode_base64_loop1.body json.max_bytes
      mvcgen <;> (try simp only [Option.elim] at *) <;> grind [Sextets.push])
    (false, false, alloc.vec.Vec.new Std.U8, ⟨0, by decide⟩) (by simp [Sextets])
    (by simp only [LoopBound.steps]; grind)

@[spec] theorem decode_base64_spec (input : Slice Std.U8) :
    ⦃⌜input.val.length < 2 ^ 40⌝⦄ request.json.decode_base64 input
    ⦃⇓ r => ⌜∀ v, r = .Ok v → v.val.length ≤ input.val.length⌝⦄ := by
  refine total_iff.mpr fun short => total (P := True) ?_ trivial
  have one : ∀ len : Std.Usize, len.val ≤ input.val.length → ⦃⌜True⌝⦄
      request.json.decode_base64_loop1 input len false false (alloc.vec.Vec.new _) ⟨0, by decide⟩
      ⦃⇓ r => ⌜∀ v, r = .Ok v → v.val.length ≤ input.val.length⌝⦄ :=
    fun len le => base64_digits input len short le _ rfl
  have two : ∀ len : Std.Usize, len.val ≤ input.val.length → ⦃⌜True⌝⦄
      request.json.decode_base64_loop2 input len false false (alloc.vec.Vec.new _) ⟨0, by decide⟩
      ⦃⇓ r => ⌜∀ v, r = .Ok v → v.val.length ≤ input.val.length⌝⦄ :=
    fun len le => base64_digits input len short le _ (by
      funext a b vals i
      unfold request.json.decode_base64_loop1.body request.json.decode_base64_loop2.body
      rfl)
  unfold request.json.decode_base64
  mvcgen [one, two] <;> grind

end AuthzProof.JsonDigits
