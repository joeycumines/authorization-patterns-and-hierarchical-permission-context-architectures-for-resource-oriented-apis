module
public import AuthzProof.Triple
public import AuthzProof.JsonScanNumber

/-! Reading JSON text returns on every input and never runs past it. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do

set_option linter.deprecated.syntax false

namespace AuthzProof.JsonText
open Triple

theorem u32_size : UScalarTy.U32.size = 4294967296 := by decide
theorem u8_size : UScalarTy.U8.size = 256 := by decide

/-- Inputs short enough that positions in them never overflow. -/
abbrev Short (bytes : Slice Std.U8) : Prop := bytes.val.length + 16 < UScalarTy.Usize.size

@[spec] theorem is_space_spec (b) : ⦃⌜True⌝⦄ json.is_space b ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold json.is_space; mvcgen

@[spec] theorem skip_space_spec (bytes : Slice Std.U8) (start : Std.Usize) :
    ⦃⌜Short bytes ∧ start.val ≤ bytes.val.length⌝⦄ json.skip_space bytes start
    ⦃⇓ r => ⌜start.val ≤ r.val ∧ r.val ≤ bytes.val.length⌝⦄ := by
  refine total_iff.mpr fun pre => total (P := True) ?_ trivial
  have walk := loop_total (body := fun i => json.skip_space_loop.body bytes i)
    (fun i => start.val ≤ i.val ∧ i.val ≤ bytes.val.length) (fun i => bytes.val.length - i.val)
    (fun r => start.val ≤ r.val ∧ r.val ≤ bytes.val.length)
    (by
      intro i inv
      unfold json.skip_space_loop.body
      mvcgen <;> grind)
    start ⟨Nat.le_refl _, pre.2⟩ (by simp only [LoopBound.steps]; grind)
  exact walk

@[spec] theorem match_literal_spec (bytes : Slice Std.U8) (start : Std.Usize) (lit : Slice Std.U8) :
    ⦃⌜Short bytes ∧ start.val ≤ bytes.val.length ∧ lit.val.length ≤ 8⌝⦄
    json.match_literal bytes start lit
    ⦃⇓ r => ⌜r = true → start.val + lit.val.length ≤ bytes.val.length⌝⦄ := by
  refine total_iff.mpr fun pre => total (P := True) ?_ trivial
  unfold json.match_literal
  by_cases room : start.val + lit.val.length ≤ bytes.val.length
  · have walk := loop_total (body := fun i => json.match_literal_loop.body bytes start lit i)
      (fun i => i.val ≤ lit.val.length) (fun i => lit.val.length - i.val) (fun _ => True)
      (by
        intro i inv
        unfold json.match_literal_loop.body
        mvcgen <;> grind)
      ⟨0, by decide⟩ (Nat.zero_le _) (by simp only [LoopBound.steps]; grind)
    unfold json.match_literal_loop
    mvcgen [walk] <;> grind
  · mvcgen <;> grind

@[spec] theorem hex_digit_spec (b : Std.U8) :
    ⦃⌜True⌝⦄ json.hex_digit b ⦃⇓ r => ⌜r.elim True (·.val < 16)⌝⦄ := by
  unfold json.hex_digit
  mvcgen <;> (try simp only [Option.elim, UScalar.cast_val]) <;> grind [u32_size, u8_size]

@[spec] theorem hex4_spec (bytes : Slice Std.U8) (start : Std.Usize) :
    ⦃⌜Short bytes ∧ start.val ≤ bytes.val.length⌝⦄ json.hex4 bytes start
    ⦃⇓ r => ⌜∀ n, r = .Ok n → n.val < 65536 ∧ start.val + 4 ≤ bytes.val.length⌝⦄ := by
  unfold json.hex4
  mvcgen <;> (try simp_all only [Option.elim]) <;> grind [u32_size]

@[spec] theorem push_utf8_spec (out : alloc.vec.Vec Std.U8) (code : Std.U32) :
    ⦃⌜out.val.length + 4 < UScalarTy.Usize.size ∧ code.val < 2097152⌝⦄ json.push_utf8 out code
    ⦃⇓ r => ⌜r.val.length ≤ out.val.length + 4⌝⦄ := by
  unfold json.push_utf8
  mvcgen <;> grind [u32_size]

/-- A parsed string ends inside the input and is shorter than the quoted text it was read from. -/
@[spec] theorem parse_string_spec (bytes : Slice Std.U8) (start : Std.Usize) :
    ⦃⌜Short bytes ∧ start.val ≤ bytes.val.length⌝⦄ json.parse_string bytes start
    ⦃⇓ r => ⌜∀ p, r = .Ok p →
      start.val + p.2.val.length + 2 ≤ p.1.val ∧ p.1.val ≤ bytes.val.length⌝⦄ := by
  refine total_iff.mpr fun pre => total (P := True) ?_ trivial
  have walk : ∀ first : Std.Usize, first.val = start.val + 1 → first.val ≤ bytes.val.length → _ :=
    fun first one inside => loop_total
    (body := fun (s : Std.Usize × alloc.vec.Vec Std.U8) => json.parse_string_loop.body bytes s.1 s.2)
    (fun s => start.val + 1 + s.2.val.length ≤ s.1.val ∧ s.1.val ≤ bytes.val.length)
    (fun s => bytes.val.length - s.1.val)
    (fun r => ∀ p, r = .Ok p →
      start.val + p.2.val.length + 2 ≤ p.1.val ∧ p.1.val ≤ bytes.val.length)
    (by
      rintro ⟨i, out⟩ inv
      dsimp only at inv ⊢
      unfold json.parse_string_loop.body
      mvcgen <;> grind [u32_size])
    (first, alloc.vec.Vec.new Std.U8) (by simp; omega) (by simp only [LoopBound.steps]; grind)
  unfold json.parse_string json.parse_string_loop
  mvcgen [walk] <;> grind

@[spec] theorem valid_utf8_spec (bytes : Slice Std.U8) :
    ⦃⌜True⌝⦄ name.valid_utf8 bytes ⦃⇓ _ => ⌜True⌝⦄ := by
  have walk : ∀ iter a b c, ⦃⌜True⌝⦄ name.valid_utf8_loop iter a b c ⦃⇓ _ => ⌜True⌝⦄ :=
    fun iter a b c => loop_total
    (body := fun (s : core.slice.iter.Iter Std.U8 × Std.U8 × Std.U8 × Std.U8) =>
      name.valid_utf8_loop.body s.1 s.2.1 s.2.2.1 s.2.2.2)
    (fun _ => True) (fun s => s.1.remaining.length) (fun _ => True)
    (by
      rintro ⟨⟨remaining⟩, a, b, c⟩ _
      dsimp only
      unfold name.valid_utf8_loop.body
      have one : ∀ a : Std.U8, (a != (⟨0, by decide⟩ : Std.U8)) = true → 1 ≤ a.val := fun a h =>
        Nat.pos_of_ne_zero fun e => (bne_iff_ne.mp h) (UScalar.val_inj e)
      cases remaining <;> mvcgen <;> grind)
    (iter, a, b, c) trivial (by simp [LoopBound.steps])
  unfold name.valid_utf8
  mvcgen [walk]

end AuthzProof.JsonText
