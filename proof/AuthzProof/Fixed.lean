module
public import Generated
public import Aeneas.Bounded.ScalarLaws
public import Aeneas.Bounded.CollectionLaws

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.Fixed

/-- Little-endian radix-256 notation. The head is the least significant byte. -/
inductive Little : List Std.U8 → Nat → Prop
  | empty : Little [] 0
  | cons (b : Std.U8) (high : Little xs n) : Little (b :: xs) (b.val + 256 * n)

theorem Little.unique {xs x y} (a : Little xs x) (b : Little xs y) : x = y := by
  induction a generalizing y with
  | empty => cases b; rfl
  | cons _ _ ih => cases b with | cons _ h => rw [ih h]

theorem Little.bound {xs n} (a : Little xs n) : n < 256 ^ xs.length := by
  induction a with
  | empty => decide
  | cons b _ ih =>
    have : b.val < 256 := b.bound
    rw [List.length_cons, Nat.pow_succ]
    omega

private abbrev step (input : Slice Std.U8) (width : Std.Usize) :=
  fun (i, v) => wire.fixed_loop.body input width i v

private theorem before_suffix {α} (input : Slice α) (idx : Std.Usize) (before : List α)
    (b : α) (after : List α) (layout : input.val = before ++ b :: after)
    (pos : idx.val = before.length) : Slice.index_usize input idx = .ok b := by
  apply Slice.index_usize_eq_ok_iff.mpr
  have h : idx.val < input.val.length := by simp [layout, pos]
  refine ⟨h, ?_⟩
  simp only [layout, pos]
  rw [List.getElem_append_right (Nat.le_refl _)]
  simp

-- The Rust fold goes backwards. At each step `done` is the suffix already
-- read, `pending` is in access order, and `rest` is outside the word.
private theorem scan (input : Slice Std.U8) (width : Std.Usize) (small : width.val ≤ 8)
    (pending done rest : List Std.U8) (i : Std.Usize) (acc : Std.U64)
    (layout : input.val = pending.reverse ++ (done ++ rest))
    (size : pending.length + i.val = width.val) (read : done.length = i.val)
    (known : Little done acc.val) :
    ∃ out : Std.U64, Runs (step input width) (i, acc) (pending.length + 1) (.ok out) ∧
      Little (pending.reverse ++ done) out.val := by
  induction pending generalizing done i acc with
  | nil =>
    have stop : ¬ i < width := by
      change ¬ i.val < width.val
      simp only [List.length_nil] at size
      omega
    refine ⟨acc, .done ?_, known⟩
    simp [step, wire.fixed_loop.body, stop]
  | cons b pending ih =>
    simp only [List.length_cons] at size
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at layout ⊢
    have before : i < width := by change i.val < width.val; omega
    have nextBound : i.val + 1 < UScalarTy.Usize.size := by
      change i.val + 1 < 18446744073709551616
      omega
    have posBound : pending.length < UScalarTy.Usize.size := by
      change pending.length < 18446744073709551616
      omega
    let next : Std.Usize := ⟨i.val + 1, nextBound⟩
    let pos : Std.Usize := ⟨pending.length, posBound⟩
    have limit : 256 ^ (b :: done).length ≤ UScalarTy.U64.size := by
      rw [show UScalarTy.U64.size = 256 ^ 8 by decide]
      exact Nat.pow_le_pow_right (by decide : 0 < 256)
        (show (b :: done).length ≤ 8 by simp only [List.length_cons]; omega)
    have fits : acc.val * 256 + b.val < UScalarTy.U64.size := by
      have := Nat.lt_of_lt_of_le (Little.cons b known).bound limit
      omega
    let shifted : Std.U64 := ⟨acc.val * 256, Nat.lt_of_le_of_lt (Nat.le_add_right ..) fits⟩
    let value : Std.U64 := ⟨acc.val * 256 + b.val, fits⟩
    have incr : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok next :=
      UScalar.add_eq_ok_iff.mpr rfl
    have mul : acc * (⟨256, by decide⟩ : Std.U64) = Result.ok shifted :=
      UScalar.mul_eq_ok_iff.mpr rfl
    have sub : width - next = Result.ok pos := by
      apply UScalar.sub_eq_ok_iff.mpr
      dsimp [pos, next]
      omega
    have index := before_suffix input pos pending.reverse b (done ++ rest) layout
      (by simp [pos])
    have add : shifted + UScalar.cast .U64 b = Result.ok value := by
      apply UScalar.add_eq_ok_iff.mpr
      rw [UScalar.cast_val_of_bits_le _ (by decide : UScalarTy.U8.bits ≤ UScalarTy.U64.bits)]
    have more : Little (b :: done) value.val := by
      change Little _ (acc.val * 256 + b.val)
      rw [Nat.mul_comm, Nat.add_comm]
      exact .cons _ known
    obtain ⟨out, run, complete⟩ := ih (b :: done) next value layout
      (by dsimp [next]; omega) (by simp [read, next]) more
    refine ⟨out, .cont ?_ run, complete⟩
    simp [step, wire.fixed_loop.body, before, incr, mul, sub, index, lift, add]

abbrev Decoded := core.result.Result Std.U64 wire.Error

def Meaning (xs : List Std.U8) (width : Nat) (answer : Decoded) : Prop :=
  match answer with
  | .Ok v => width ≤ xs.length ∧ Little (xs.take width) v.val
  | .Err e => xs.length < width ∧ e = .Truncated

theorem total (input : Slice Std.U8) (width : Std.Usize) (small : width.val ≤ 8) :
    ∃ answer, wire.fixed input width = .ok answer ∧ Meaning input.val width.val answer := by
  by_cases short : width > input.len
  · exact ⟨.Err .Truncated, by simp [wire.fixed, short],
      by rw [← input.len_val]; exact short, rfl⟩
  have fits : width.val ≤ input.val.length := by
    rw [← input.len_val]; exact Nat.le_of_not_gt short
  obtain ⟨out, run, word⟩ := scan input width small (input.val.take width.val).reverse
    [] (input.val.drop width.val) ⟨0, by decide⟩ ⟨0, by decide⟩ (by simp)
    (by simp [Nat.min_eq_left fits]) rfl .empty
  have bound : (input.val.take width.val).reverse.length + 1 ≤ UScalarTy.Usize.size := by
    rw [List.length_reverse, List.length_take, Nat.min_eq_left fits]
    exact width.bound
  have eq : wire.fixed_loop input width ⟨0, by decide⟩ ⟨0, by decide⟩ = .ok out :=
    run.iterate_eq bound
  refine ⟨.Ok out, by simp [wire.fixed, short, eq], fits, ?_⟩
  simpa using word

theorem exact_result (input : Slice Std.U8) (width : Std.Usize) (small : width.val ≤ 8)
    (answer : Decoded) : wire.fixed input width = .ok answer ↔
      Meaning input.val width.val answer := by
  obtain ⟨actual, eq, spec⟩ := total input width small
  rw [eq, Result.ok.injEq]
  constructor
  · rintro rfl; exact spec
  · intro h
    cases actual <;> cases answer <;> simp only [Meaning] at spec h
    · exact congrArg core.result.Result.Ok (UScalar.val_inj (spec.2.unique h.2))
    · omega
    · omega
    · exact congrArg core.result.Result.Err (spec.2.trans h.2.symm)

theorem octets :
    wire.fixed (Str.ofBytes [1,2,3,4,5,6,7,8,9]).bytes ⟨8, by decide⟩ =
      .ok (.Ok ⟨0x0807060504030201, by decide⟩) := rfl

theorem short :
    wire.fixed (Str.ofBytes [1,2,3]).bytes ⟨4, by decide⟩ = .ok (.Err .Truncated) := rfl

end AuthzProof.Fixed
