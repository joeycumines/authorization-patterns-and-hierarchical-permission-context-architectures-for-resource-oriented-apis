module
public import AuthzProof.Prefix

/-! The base-128 words of the protobuf wire format, and what a writer that
    only appends to its output does. -/

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)

namespace AuthzProof.ContextProto

abbrev Bytes := List Std.U8
abbrev Out := Vec Std.U8

/-- The shortest little-endian base-128 spelling of a number. -/
inductive Digits : Nat → Bytes → Prop
  | last (small : v < 128) (same : b.val = v) : Digits v [b]
  | more (big : 128 ≤ v) (low : b.val = v % 128 + 128) (high : Digits (v / 128) rest) :
      Digits v (b :: rest)

/-- Appends exactly these bytes. When they do not fit, nothing is returned. -/
def Adds (f : Out → Result Out) (bs : Bytes) : Prop :=
  ∀ out r, f out = .ok r ↔ r.val = out.val ++ bs

theorem bind_ok_iff {α β : Type} {x : Result α} {f : α → Result β} {r : β} :
    (do let a ← x; f a) = .ok r ↔ ∃ a, x = .ok a ∧ f a = .ok r := by
  cases x <;> simp

theorem Adds.seq {f g : Out → Result Out} {a b : Bytes} (hf : Adds f a) (hg : Adds g b) :
    Adds (fun out => do let o ← f out; g o) (a ++ b) := by
  intro out r
  rw [bind_ok_iff]
  constructor
  · rintro ⟨m, h, k⟩
    rw [(hg m r).mp k, (hf out m).mp h, List.append_assoc]
  · intro h
    have room : (out.val ++ a).length < UScalarTy.Usize.size := by
      have := r.bound; rw [h] at this; simp at this ⊢; omega
    exact ⟨⟨out.val ++ a, room⟩, (hf _ _).mpr rfl, (hg _ _).mpr (by simp [h])⟩

theorem Adds.none : Adds (fun out => .ok out) [] := fun out r => by
  simp only [Result.ok.injEq, List.append_nil]
  exact ⟨fun h => h ▸ rfl, fun h => (Slice.val_inj h).symm⟩

theorem extend_adds (s : Slice Std.U8) :
    Adds (fun out => alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s) s.val := by
  intro out r
  constructor
  · intro h
    obtain ⟨_, ys, c, e⟩ := alloc.vec.Vec.extend_from_slice_eq_ok_iff.mp h
    have self : alloc.vec.ClonesTo core.clone.CloneU8 s.val s.val :=
      alloc.vec.ClonesTo.self_iff.mpr fun _ _ => rfl
    have same : ys = s.val := by
      have a := alloc.vec.cloneElements_eq_ok_iff.mpr c
      have b := alloc.vec.cloneElements_eq_ok_iff.mpr self
      exact Result.ok.inj (a.symm.trans b)
    rw [e, same]
  · intro h
    refine alloc.vec.Vec.extend_from_slice_eq_ok_iff.mpr
      ⟨?_, s.val, alloc.vec.ClonesTo.self_iff.mpr fun _ _ => rfl, h⟩
    have := r.bound; rw [h] at this; simpa using this

/-! ## Words -/

private theorem digits_loop (v : Std.U64) (bs : Bytes) (h : Digits v.val bs) (out r : Out)
    (steps : Std.Usize) (k fuel : Nat) (reach : v.val < 128 ^ (k + 1)) (left : steps.val + k < 12) (fuelled : k < fuel) :
    (do let (o, w) ← iterate (fun (o, w, s) => wire.put_varint_loop.body o w s) fuel (out, v, steps)
        let i ← lift (UScalar.cast .U8 w)
        alloc.vec.Vec.push o i) = .ok r ↔ r.val = out.val ++ bs := by
  have u8 : UScalarTy.U8.size = 256 := by decide
  induction k generalizing v bs out steps fuel with
  | zero =>
    obtain ⟨fuel, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
    have small : v.val < 128 := by simpa using reach
    cases h with
    | more big => omega
    | @last _ b _ same =>
      have stop : ¬ v ≥ (⟨128, by decide⟩ : Std.U64) := by change ¬ 128 ≤ v.val; omega
      have byte : UScalar.cast .U8 v = b := UScalar.val_inj (by rw [UScalar.cast_val, same, u8]; omega)
      simp only [iterate, wire.put_varint_loop.body, stop, ↓reduceIte, bind_ok, lift, byte]
      exact alloc.vec.Vec.push_eq_ok_iff
  | succ k ih =>
    obtain ⟨fuel, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
    cases h with
    | @last _ b small same =>
      have stop : ¬ v ≥ (⟨128, by decide⟩ : Std.U64) := by change ¬ 128 ≤ v.val; omega
      have byte : UScalar.cast .U8 v = b := UScalar.val_inj (by rw [UScalar.cast_val, same, u8]; omega)
      simp only [iterate, wire.put_varint_loop.body, stop, ↓reduceIte, bind_ok, lift, byte]
      exact alloc.vec.Vec.push_eq_ok_iff
    | @more _ rest b big low high =>
      have go : v ≥ (⟨128, by decide⟩ : Std.U64) := big
      have room : steps < (⟨12, by decide⟩ : Std.Usize) := by change steps.val < 12; omega
      have u64 := v.bound
      let q : Std.U64 := ⟨v.val / 128, by omega⟩
      let m : Std.U64 := ⟨v.val % 128, by omega⟩
      let l : Std.U8 := ⟨v.val % 128, by omega⟩
      have mod : v % (⟨128, by decide⟩ : Std.U64) = Result.ok m := UScalar.mod_eq_ok_iff.mpr ⟨by decide, rfl⟩
      have div : v / (⟨128, by decide⟩ : Std.U64) = Result.ok q := UScalar.div_eq_ok_iff.mpr ⟨by decide, rfl⟩
      have cast : UScalar.cast .U8 m = l := UScalar.val_inj (by rw [UScalar.cast_val, u8]; simp only [m, l]; omega)
      have add : l + (⟨128, by decide⟩ : Std.U8) = Result.ok b := UScalar.add_eq_ok_iff.mpr low
      have wide : steps.val + 1 < UScalarTy.Usize.size := by
        have : 100 < UScalarTy.Usize.size := by decide
        omega
      have step : steps + (⟨1, by decide⟩ : Std.Usize) = Result.ok ⟨steps.val + 1, wide⟩ := UScalar.add_eq_ok_iff.mpr rfl
      have small : v.val / 128 < 128 ^ (k + 1) := by
        rw [Nat.pow_succ] at reach; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact reach)
      have next := fun o => ih q rest high o ⟨steps.val + 1, wide⟩ fuel small
        (by change steps.val + 1 + k < 12; omega) (by omega)
      by_cases fits : out.val.length + 1 < UScalarTy.Usize.size
      · have push := alloc.vec.Vec.push_of_lt out b fits
        simp only [iterate, wire.put_varint_loop.body, go, room, ↓reduceIte, bind_ok, lift, mod, cast, add, push, div, step]
        exact (next _).trans (by simp)
      · have push : alloc.vec.Vec.push out b = .fail .maximumSizeExceeded :=
          alloc.vec.Vec.push_eq_fail_iff.mpr ⟨by omega, rfl⟩
        simp only [iterate, wire.put_varint_loop.body, go, room, ↓reduceIte, bind_ok, lift, mod, cast, add, push]
        constructor
        · intro h; cases h
        · intro h
          have := r.bound; rw [h] at this; simp at this; omega

theorem varint_adds (v : Std.U64) {bs : Bytes} (h : Digits v.val bs) :
    Adds (fun out => wire.put_varint out v) bs := by
  intro out r
  exact digits_loop v bs h out r ⟨0, by decide⟩ 9 _
    (Nat.lt_of_lt_of_le v.bound (by decide)) (by decide) (by change 9 < UScalarTy.Usize.size - 0; decide)

/-- The shortest spelling of a number, as a function. -/
def varint (v : Nat) : Bytes :=
  if v < 128 then [⟨v % 128, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩]
  else ⟨v % 128 + 128, by have := Nat.mod_lt v (show 0 < 128 by decide); change _ < 256; omega⟩ :: varint (v / 128)

theorem digits_varint (v : Nat) : Digits v (varint v) := by
  induction v using varint.induct with
  | case1 v small => rw [varint, ite_eq_left small]; exact .last small (Nat.mod_eq_of_lt small)
  | case2 v big ih => rw [varint, ite_eq_right big]; exact .more (Nat.le_of_not_lt big) rfl ih

theorem varint_byte {v : Nat} (small : v < 128) : (varint v).map UScalar.val = [v] := by
  rw [varint, ite_eq_left small]; simp [Nat.mod_eq_of_lt small]

theorem varint_some (v : Nat) : varint v ≠ [] := by rw [varint]; split <;> simp

/-- A word ends where its first byte below 128 is, so what follows it is known. -/
theorem varint_tells {v w : Nat} {a b : Bytes} (h : varint v ++ a = varint w ++ b) : v = w ∧ a = b := by
  induction v using varint.induct generalizing w with
  | case1 v small =>
    rw [varint, ite_eq_left small] at h
    rw [varint] at h
    split at h
    · rename_i small'
      simp only [List.singleton_append, List.cons.injEq] at h
      have := congrArg UScalar.val h.1
      simp only [Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt small'] at this
      exact ⟨this, h.2⟩
    · simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      have := congrArg UScalar.val h.1
      simp only at this
      omega
  | case2 v big ih =>
    rw [varint, ite_eq_right big] at h
    conv at h => rhs; rw [varint]
    split at h
    · simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      have := congrArg UScalar.val h.1
      simp only at this
      omega
    · simp only [List.cons_append, List.cons.injEq] at h
      have head := congrArg UScalar.val h.1
      simp only at head
      obtain ⟨high, rest⟩ := ih h.2
      exact ⟨by omega, rest⟩

theorem varint_length (v : Nat) (k : Nat) (h : v < 128 ^ (k + 1)) : (varint v).length ≤ k + 1 := by
  induction k generalizing v with
  | zero => rw [varint, ite_eq_left (by simpa using h)]; simp
  | succ k ih =>
    rw [varint]
    split
    · simp
    · have := ih (v / 128) (by rw [Nat.pow_succ] at h; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h))
      simp only [List.length_cons]; omega

end AuthzProof.ContextProto
