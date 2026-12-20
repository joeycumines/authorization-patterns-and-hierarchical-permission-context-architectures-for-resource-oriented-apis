module
public import AuthzProof.RequestTotalComplete
public import AuthzProof.CatalogSize
public import AuthzProof.Primitives

/-! Complete totality and exact refusal classification of the ProtoJSON
    request decoder: the raw JSON parser (`json.parse` and its string,
    number, escape, whitespace and attachment helpers), the schema-driven
    decoder (`request.json.decode` / `decode_loop` / `decode_task` and all
    reachable scalar, base64, timestamp, duration, field-mask, map, array
    and object helpers). -/

@[expose] public section
open Aeneas.Bounded authz
open core.slice.iter
open AuthzProof.RequestTotalLaws
open AuthzProof.RequestInnerLaws
open AuthzProof.Primitives

namespace AuthzProof.RequestJsonComplete

private theorem total_of_ok {α : Type} {r : Result α} {a : α} (h : r = Result.ok a) : Total r :=
  ⟨a, h⟩

private theorem total_bind_ok {α β : Type} {r : Result α} {k : α → Result β}
    (hr : Total r) (hk : ∀ a, Total (k a)) : Total (r >>= k) := by
  rcases hr with ⟨a, rfl⟩
  exact hk a

private theorem usize_add1_ok (i : Std.Usize) (h : i.val + 1 < UScalarTy.Usize.size) :
    ∃ next : Std.Usize,
      i + (⟨1, by decide⟩ : Std.Usize) = Result.ok next ∧ next.val = i.val + 1 :=
  ⟨⟨i.val + 1, h⟩, UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) h, rfl⟩

private theorem usize_add1_lt (i : Std.Usize) (h : i.val + 1 < UScalarTy.Usize.size) :
    i + (⟨1, by decide⟩ : Std.Usize) = Result.ok ⟨i.val + 1, h⟩ :=
  UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) h

private theorem is_space_total (b : Std.U8) : Total (json.is_space b) := by
  unfold json.is_space
  split <;> exact ⟨_, rfl⟩

private theorem skip_space_loop_total (bytes : Slice Std.U8) :
    ∀ pos : Std.Usize, pos.val ≤ bytes.val.length →
      Total (json.skip_space_loop bytes pos) := by
  classical
  apply loop_total_index
    (fun pos => json.skip_space_loop.body bytes pos) (fun pos => pos) bytes.len
    (by intro x; simp [LoopBound.steps])
    (by simpa [usize_size] using bytes.bound)
    (fun pos => pos.val ≤ bytes.val.length)
  · intro x hx
    unfold json.skip_space_loop.body
    dsimp only
    by_cases hlt : x < Slice.len bytes
    · rw [ite_eq_left hlt]
      have hltv : x.val < bytes.val.length := hlt
      rw [Slice.index_usize_of_lt bytes x hltv]
      simp only [bind_ok]
      obtain ⟨b, hb⟩ := is_space_total (bytes.val[x.val]'hltv)
      rw [hb]
      simp only [bind_ok]
      cases b with
      | true =>
        have hroom : x.val + 1 < UScalarTy.Usize.size := by
          have hbnd := bytes.bound; rw [usize_size] at hbnd ⊢; omega
        rw [usize_add1_lt x hroom]
        exact ⟨_, rfl⟩
      | false => exact ⟨_, rfl⟩
    · rw [ite_eq_right hlt]
      exact ⟨_, rfl⟩
  · intro x y hx hbodyEq
    by_cases hlt : x < Slice.len bytes
    · unfold json.skip_space_loop.body at hbodyEq
      dsimp only at hbodyEq
      rw [ite_eq_left hlt] at hbodyEq
      have hltv : x.val < bytes.val.length := hlt
      rw [Slice.index_usize_of_lt bytes x hltv] at hbodyEq
      simp only [bind_ok] at hbodyEq
      obtain ⟨b, hb⟩ := is_space_total (bytes.val[x.val]'hltv)
      rw [hb] at hbodyEq
      simp only [bind_ok] at hbodyEq
      cases b with
      | true =>
        have hroom : x.val + 1 < UScalarTy.Usize.size := by
          have hbnd := bytes.bound; rw [usize_size] at hbnd ⊢; omega
        rw [usize_add1_lt x hroom] at hbodyEq
        simp only [bind_ok] at hbodyEq
        injection hbodyEq with hc
        injection hc with hy
        refine ⟨?_, ?_, hlt⟩
        · rw [← hy]; exact Nat.succ_le_of_lt hlt
        · rw [← hy]
      | false => simp at hbodyEq
    · unfold json.skip_space_loop.body at hbodyEq
      dsimp only at hbodyEq
      rw [ite_eq_right hlt] at hbodyEq
      simp at hbodyEq
  · intro x hx; exact hx

theorem skip_space_total (bytes : Slice Std.U8) (pos : Std.Usize)
    (hpos : pos.val ≤ bytes.val.length) : Total (json.skip_space bytes pos) :=
  skip_space_loop_total bytes pos hpos

theorem skip_space_total_zero (bytes : Slice Std.U8) :
    Total (json.skip_space bytes (⟨0, by decide⟩ : Std.Usize)) :=
  skip_space_total bytes ⟨0, by decide⟩ (Nat.zero_le _)

private theorem hex_digit_digit_spec (b : Std.U8)
    (h1 : (⟨48, by decide⟩ : Std.U8) ≤ b)
    (h2 : b ≤ (⟨57, by decide⟩ : Std.U8)) :
    ∃ o : Option Std.U32,
      (do
        let i ← b - (⟨48, by decide⟩ : Std.U8)
        let i1 ← lift (UScalar.cast .U32 i)
        Result.ok (some i1)) = Result.ok o ∧
      ∀ v, o = some v → v.val < 16 := by
  let i : Std.U8 := ⟨b.val - 48, by
    have hb := b.bound
    have hs : UScalarTy.U8.size = 256 := by decide
    omega⟩
  have hi : b - (⟨48, by decide⟩ : Std.U8) = Result.ok i :=
    UScalar.sub_of_le b (⟨48, by decide⟩ : Std.U8) h1
  have h1v : 48 ≤ b.val := h1
  have h2v : b.val ≤ 57 := h2
  have hlt : i.val < 16 := by change b.val - 48 < 16; omega
  have hcast : (UScalar.cast .U32 i).val = i.val := by
    apply UScalar.cast_val_of_lt
    exact Nat.lt_of_lt_of_le hlt (by decide)
  refine ⟨some (UScalar.cast .U32 i), ?_, ?_⟩
  · rw [hi]; simp only [bind_ok, lift]
  · intro v hv; injection hv with hv; subst hv
    rw [hcast]; exact hlt

private theorem hex_digit_lower_spec (b : Std.U8)
    (h1 : (⟨97, by decide⟩ : Std.U8) ≤ b)
    (h2 : b ≤ (⟨102, by decide⟩ : Std.U8)) :
    ∃ o : Option Std.U32,
      (do
        let i ← b - (⟨97, by decide⟩ : Std.U8)
        let i1 ← i + (⟨10, by decide⟩ : Std.U8)
        let i2 ← lift (UScalar.cast .U32 i1)
        Result.ok (some i2)) = Result.ok o ∧
      ∀ v, o = some v → v.val < 16 := by
  let i : Std.U8 := ⟨b.val - 97, by
    have hb := b.bound
    have hs : UScalarTy.U8.size = 256 := by decide
    omega⟩
  have hi : b - (⟨97, by decide⟩ : Std.U8) = Result.ok i :=
    UScalar.sub_of_le b (⟨97, by decide⟩ : Std.U8) h1
  have h1v : 97 ≤ b.val := h1
  have h2v : b.val ≤ 102 := h2
  let j : Std.U8 := ⟨b.val - 97 + 10, by
    have hb := b.bound
    have hs : UScalarTy.U8.size = 256 := by decide
    omega⟩
  have hroom : i.val + (⟨10, by decide⟩ : Std.U8).val < UScalarTy.U8.size := by
    change b.val - 97 + 10 < UScalarTy.U8.size
    have hs : UScalarTy.U8.size = 256 := by decide
    omega
  have hj : i + (⟨10, by decide⟩ : Std.U8) = Result.ok j :=
    UScalar.add_of_lt i (⟨10, by decide⟩ : Std.U8) hroom
  have hlt : j.val < 16 := by change b.val - 97 + 10 < 16; omega
  have hcast : (UScalar.cast .U32 j).val = j.val := by
    apply UScalar.cast_val_of_lt
    exact Nat.lt_of_lt_of_le hlt (by decide)
  refine ⟨some (UScalar.cast .U32 j), ?_, ?_⟩
  · rw [hi]; simp only [bind_ok]
    rw [hj]; simp only [bind_ok, lift]
  · intro v hv; injection hv with hv; subst hv
    rw [hcast]; exact hlt

private theorem hex_digit_upper_spec (b : Std.U8)
    (h1 : (⟨65, by decide⟩ : Std.U8) ≤ b)
    (h2 : b ≤ (⟨70, by decide⟩ : Std.U8)) :
    ∃ o : Option Std.U32,
      (do
        let i ← b - (⟨65, by decide⟩ : Std.U8)
        let i1 ← i + (⟨10, by decide⟩ : Std.U8)
        let i2 ← lift (UScalar.cast .U32 i1)
        Result.ok (some i2)) = Result.ok o ∧
      ∀ v, o = some v → v.val < 16 := by
  let i : Std.U8 := ⟨b.val - 65, by
    have hb := b.bound
    have hs : UScalarTy.U8.size = 256 := by decide
    omega⟩
  have hi : b - (⟨65, by decide⟩ : Std.U8) = Result.ok i :=
    UScalar.sub_of_le b (⟨65, by decide⟩ : Std.U8) h1
  have h1v : 65 ≤ b.val := h1
  have h2v : b.val ≤ 70 := h2
  let j : Std.U8 := ⟨b.val - 65 + 10, by
    have hb := b.bound
    have hs : UScalarTy.U8.size = 256 := by decide
    omega⟩
  have hroom : i.val + (⟨10, by decide⟩ : Std.U8).val < UScalarTy.U8.size := by
    change b.val - 65 + 10 < UScalarTy.U8.size
    have hs : UScalarTy.U8.size = 256 := by decide
    omega
  have hj : i + (⟨10, by decide⟩ : Std.U8) = Result.ok j :=
    UScalar.add_of_lt i (⟨10, by decide⟩ : Std.U8) hroom
  have hlt : j.val < 16 := by change b.val - 65 + 10 < 16; omega
  have hcast : (UScalar.cast .U32 j).val = j.val := by
    apply UScalar.cast_val_of_lt
    exact Nat.lt_of_lt_of_le hlt (by decide)
  refine ⟨some (UScalar.cast .U32 j), ?_, ?_⟩
  · rw [hi]; simp only [bind_ok]
    rw [hj]; simp only [bind_ok, lift]
  · intro v hv; injection hv with hv; subst hv
    rw [hcast]; exact hlt

private theorem hex_digit_spec (b : Std.U8) :
    ∃ o : Option Std.U32,
      json.hex_digit b = Result.ok o ∧ ∀ v, o = some v → v.val < 16 := by
  unfold json.hex_digit
  repeat (first
    | (apply hex_digit_digit_spec b <;> assumption)
    | (apply hex_digit_lower_spec b <;> assumption)
    | (apply hex_digit_upper_spec b <;> assumption)
    | split
    | exact ⟨none, rfl, fun v hv => by cases hv⟩)

private theorem hex_digit_total (b : Std.U8) : Total (json.hex_digit b) := by
  obtain ⟨o, ho, _⟩ := hex_digit_spec b
  exact ⟨o, ho⟩

private theorem hex4_finish_spec (a b c d : Std.U32)
    (ha : a.val < 16) (hb : b.val < 16) (hc : c.val < 16) (hd : d.val < 16) :
    ∃ v : Std.U32,
      (do
        let i9 ← a * (⟨4096, by decide⟩ : Std.U32)
        let i10 ← b * (⟨256, by decide⟩ : Std.U32)
        let i11 ← i9 + i10
        let i12 ← c * (⟨16, by decide⟩ : Std.U32)
        let i13 ← i11 + i12
        let i14 ← i13 + d
        Result.ok (core.result.Result.Ok i14 : core.result.Result Std.U32 json.Error)) =
        Result.ok (core.result.Result.Ok v : core.result.Result Std.U32 json.Error) := by
  have hleA : a.val ≤ 15 := Nat.le_of_lt_succ ha
  have hleB : b.val ≤ 15 := Nat.le_of_lt_succ hb
  have hleC : c.val ≤ 15 := Nat.le_of_lt_succ hc
  have hleD : d.val ≤ 15 := Nat.le_of_lt_succ hd
  have ma : a.val * 4096 ≤ 61440 := Nat.mul_le_mul_right 4096 hleA
  have mb : b.val * 256 ≤ 3840 := Nat.mul_le_mul_right 256 hleB
  have mc : c.val * 16 ≤ 240 := Nat.mul_le_mul_right 16 hleC
  have h9 : a.val * 4096 < UScalarTy.U32.size :=
    Nat.lt_of_le_of_lt ma (by decide)
  let i9 : Std.U32 := ⟨a.val * 4096, h9⟩
  have e9 : a * (⟨4096, by decide⟩ : Std.U32) = Result.ok i9 := UScalar.mul_of_lt a _ h9
  have h10 : b.val * 256 < UScalarTy.U32.size :=
    Nat.lt_of_le_of_lt mb (by decide)
  let i10 : Std.U32 := ⟨b.val * 256, h10⟩
  have e10 : b * (⟨256, by decide⟩ : Std.U32) = Result.ok i10 := UScalar.mul_of_lt b _ h10
  have h11 : i9.val + i10.val < UScalarTy.U32.size := by
    change a.val * 4096 + b.val * 256 < UScalarTy.U32.size
    exact Nat.lt_of_le_of_lt (Nat.add_le_add ma mb) (by decide)
  let i11 : Std.U32 := ⟨i9.val + i10.val, h11⟩
  have e11 : i9 + i10 = Result.ok i11 := UScalar.add_of_lt i9 i10 h11
  have h12 : c.val * 16 < UScalarTy.U32.size :=
    Nat.lt_of_le_of_lt mc (by decide)
  let i12 : Std.U32 := ⟨c.val * 16, h12⟩
  have e12 : c * (⟨16, by decide⟩ : Std.U32) = Result.ok i12 := UScalar.mul_of_lt c _ h12
  have h13 : i11.val + i12.val < UScalarTy.U32.size := by
    change (a.val * 4096 + b.val * 256) + c.val * 16 < UScalarTy.U32.size
    exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add ma mb) mc) (by decide)
  let i13 : Std.U32 := ⟨i11.val + i12.val, h13⟩
  have e13 : i11 + i12 = Result.ok i13 := UScalar.add_of_lt i11 i12 h13
  have h14 : i13.val + d.val < UScalarTy.U32.size := by
    change (a.val * 4096 + b.val * 256 + c.val * 16) + d.val < UScalarTy.U32.size
    exact Nat.lt_of_le_of_lt
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ma mb) mc) hleD) (by decide)
  let i14 : Std.U32 := ⟨i13.val + d.val, h14⟩
  have e14 : i13 + d = Result.ok i14 := UScalar.add_of_lt i13 d h14
  refine ⟨i14, ?_⟩
  rw [e9]; simp only [bind_ok]
  rw [e10]; simp only [bind_ok]
  rw [e11]; simp only [bind_ok]
  rw [e12]; simp only [bind_ok]
  rw [e13]; simp only [bind_ok]
  rw [e14]; simp only [bind_ok]

private theorem hex4_total (bytes : Slice Std.U8) (pos : Std.Usize)
    (hroom : pos.val + 4 < UScalarTy.Usize.size) :
    Total (json.hex4 bytes pos) := by
  unfold json.hex4
  dsimp only
  have hadd : pos + (⟨4, by decide⟩ : Std.Usize) =
      Result.ok ⟨pos.val + 4, hroom⟩ :=
    UScalar.add_of_lt pos (⟨4, by decide⟩ : Std.Usize) hroom
  rw [hadd]
  simp only [bind_ok]
  by_cases hgt : (⟨pos.val + 4, hroom⟩ : Std.Usize) > bytes.len
  · rw [ite_eq_left hgt]
    exact ⟨_, rfl⟩
  · rw [ite_eq_right hgt]
    have hle : pos.val + 4 ≤ bytes.val.length := by
      have hnot : ¬ (bytes.val.length < pos.val + 4) := by
        intro hv
        apply hgt
        change bytes.val.length < pos.val + 4
        exact hv
      omega
    have h0 : pos.val < bytes.val.length := by omega
    rw [Slice.index_usize_of_lt bytes pos h0]
    simp only [bind_ok]
    obtain ⟨o, ho, hbound⟩ := hex_digit_spec (bytes.val[pos.val]'h0)
    rw [ho]
    cases o with
    | none => exact ⟨_, rfl⟩
    | some a =>
      have ha := hbound a rfl
      simp only [bind_ok]
      have hroom1 : pos.val + 1 < UScalarTy.Usize.size := by omega
      rw [UScalar.add_of_lt pos (⟨1, by decide⟩ : Std.Usize) hroom1]
      simp only [bind_ok]
      have h1 : pos.val + 1 < bytes.val.length := by omega
      rw [Slice.index_usize_of_lt bytes ⟨pos.val + 1, hroom1⟩ h1]
      simp only [bind_ok]
      obtain ⟨o1, ho1, hbound1⟩ := hex_digit_spec (bytes.val[pos.val + 1]'h1)
      rw [ho1]
      cases o1 with
      | none => exact ⟨_, rfl⟩
      | some b =>
        have hb := hbound1 b rfl
        simp only [bind_ok]
        have hroom2 : pos.val + 2 < UScalarTy.Usize.size := by omega
        rw [UScalar.add_of_lt pos (⟨2, by decide⟩ : Std.Usize) hroom2]
        simp only [bind_ok]
        have h2 : pos.val + 2 < bytes.val.length := by omega
        rw [Slice.index_usize_of_lt bytes ⟨pos.val + 2, hroom2⟩ h2]
        simp only [bind_ok]
        obtain ⟨o2, ho2, hbound2⟩ := hex_digit_spec (bytes.val[pos.val + 2]'h2)
        rw [ho2]
        cases o2 with
        | none => exact ⟨_, rfl⟩
        | some c =>
          have hc := hbound2 c rfl
          simp only [bind_ok]
          have hroom3 : pos.val + 3 < UScalarTy.Usize.size := by omega
          rw [UScalar.add_of_lt pos (⟨3, by decide⟩ : Std.Usize) hroom3]
          simp only [bind_ok]
          have h3 : pos.val + 3 < bytes.val.length := by omega
          rw [Slice.index_usize_of_lt bytes ⟨pos.val + 3, hroom3⟩ h3]
          simp only [bind_ok]
          obtain ⟨o3, ho3, hbound3⟩ := hex_digit_spec (bytes.val[pos.val + 3]'h3)
          rw [ho3]
          cases o3 with
          | none => exact ⟨_, rfl⟩
          | some d =>
            have hd := hbound3 d rfl
            simp only [bind_ok]
            obtain ⟨v, hv⟩ := hex4_finish_spec a b c d ha hb hc hd
            exact ⟨core.result.Result.Ok v, hv⟩
private theorem vec_push_u8_spec (v : alloc.vec.Vec Std.U8) (x : Std.U8)
    (h : v.val.length + 1 < UScalarTy.Usize.size) :
    ∃ o : alloc.vec.Vec Std.U8,
      alloc.vec.Vec.push v x = Result.ok o ∧ o.val.length = v.val.length + 1 := by
  refine ⟨⟨v.val ++ [x], by simpa using h⟩, alloc.vec.Vec.push_of_lt v x h, ?_⟩
  simp

private theorem vec_push_u8_total (v : alloc.vec.Vec Std.U8) (x : Std.U8)
    (h : v.val.length + 1 < UScalarTy.Usize.size) : Total (alloc.vec.Vec.push v x) := by
  obtain ⟨o, ho, _⟩ := vec_push_u8_spec v x h
  exact ⟨o, ho⟩

private theorem u32_size_val : UScalarTy.U32.size = 4294967296 := by decide
private theorem usize_size_val : UScalarTy.Usize.size = 18446744073709551616 := by decide

private theorem u32_lt_size_of_le (n : Nat) (h : n ≤ 4294967295) :
    n < UScalarTy.U32.size := by
  have hs := u32_size_val
  omega

private theorem usize_add_lt_of_lt (a k j : Nat)
    (h : a + k < UScalarTy.Usize.size) (hj : j ≤ k) :
    a + j < UScalarTy.Usize.size := by
  have hs := usize_size_val
  omega

private theorem u32_div64_lt (x : Std.U32) : x.val / 64 < 67108864 := by
  rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 64)]
  have hx : x.val < UScalarTy.U32.size := x.bound
  change x.val < 4294967296 at hx
  change x.val < 67108864 * 64
  exact hx

private theorem u32_div4096_lt (x : Std.U32) : x.val / 4096 < 1048576 := by
  rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 4096)]
  have hx : x.val < UScalarTy.U32.size := x.bound
  change x.val < 4294967296 at hx
  change x.val < 1048576 * 4096
  exact hx

private theorem u32_div262144_lt (x : Std.U32) : x.val / 262144 < 16384 := by
  rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 262144)]
  have hx : x.val < UScalarTy.U32.size := x.bound
  change x.val < 4294967296 at hx
  change x.val < 16384 * 262144
  exact hx

private theorem u32_mod64_lt (x : Std.U32) : x.val % 64 < 64 :=
  Nat.mod_lt x.val (by decide)

private theorem u32_mod4096_lt (x : Std.U32) : x.val % 4096 < 4096 :=
  Nat.mod_lt x.val (by decide)

private theorem u32_div_const_spec (k : Nat) (hk : k < UScalarTy.U32.size) (hknz : k ≠ 0)
    (x : Std.U32) :
    ∃ y : Std.U32,
      x / (⟨k, hk⟩ : Std.U32) = Result.ok y ∧ y.val = x.val / k := by
  let y : Std.U32 := ⟨x.val / k, Nat.lt_of_le_of_lt (Nat.div_le_self ..) x.bound⟩
  refine ⟨y, ?_, rfl⟩
  apply UScalar.div_of_ne_zero
  change k ≠ 0
  exact hknz

private theorem u32_mod_const_spec (k : Nat) (hk : k < UScalarTy.U32.size) (hknz : k ≠ 0)
    (x : Std.U32) :
    ∃ y : Std.U32,
      x % (⟨k, hk⟩ : Std.U32) = Result.ok y ∧ y.val = x.val % k := by
  let y : Std.U32 := ⟨x.val % k, Nat.lt_of_le_of_lt (Nat.mod_le ..) x.bound⟩
  refine ⟨y, ?_, rfl⟩
  apply UScalar.mod_of_ne_zero
  change k ≠ 0
  exact hknz

private theorem u32_add_const_spec (k : Nat) (hk : k < UScalarTy.U32.size) (x : Std.U32)
    (h : k + x.val < UScalarTy.U32.size) :
    ∃ y : Std.U32,
      (⟨k, hk⟩ : Std.U32) + x = Result.ok y ∧ y.val = k + x.val :=
  ⟨⟨k + x.val, h⟩, UScalar.add_of_lt _ x h, rfl⟩

private theorem push_utf8_total_room (out : alloc.vec.Vec Std.U8) (code : Std.U32)
    (hroom : out.val.length + 4 < UScalarTy.Usize.size) :
    Total (json.push_utf8 out code) := by
  unfold json.push_utf8
  by_cases h1 : code < (⟨128, by decide⟩ : Std.U32)
  · rw [ite_eq_left h1]
    simp only [bind_ok, lift]
    exact vec_push_u8_total out (UScalar.cast .U8 code)
      (usize_add_lt_of_lt _ 4 1 hroom (by decide))
  · rw [ite_eq_right h1]
    by_cases h2 : code < (⟨2048, by decide⟩ : Std.U32)
    · rw [ite_eq_left h2]
      obtain ⟨q, hq, hqv⟩ := u32_div_const_spec 64 (by decide) (by decide) code
      rw [hq]; simp only [bind_ok]
      have hqlt : q.val < 67108864 := by rw [hqv]; exact u32_div64_lt code
      obtain ⟨a, ha, _⟩ := u32_add_const_spec 192 (by decide) q
        (u32_lt_size_of_le _ (by omega))
      rw [ha]; simp only [bind_ok, lift]
      obtain ⟨out1, hpush1, hlen1⟩ := vec_push_u8_spec out (UScalar.cast .U8 a)
        (usize_add_lt_of_lt _ 4 1 hroom (by decide))
      rw [hpush1]; simp only [bind_ok]
      obtain ⟨m, hm, hmv⟩ := u32_mod_const_spec 64 (by decide) (by decide) code
      rw [hm]; simp only [bind_ok]
      have hmlt : m.val < 64 := by rw [hmv]; exact u32_mod64_lt code
      obtain ⟨b, hb, _⟩ := u32_add_const_spec 128 (by decide) m
        (u32_lt_size_of_le _ (by omega))
      rw [hb]; simp only [bind_ok]
      exact vec_push_u8_total out1 (UScalar.cast .U8 b)
        (by rw [hlen1]; exact usize_add_lt_of_lt _ 4 2 hroom (by decide))
    · rw [ite_eq_right h2]
      by_cases h3 : code < (⟨65536, by decide⟩ : Std.U32)
      · rw [ite_eq_left h3]
        obtain ⟨q1, hq1, hq1v⟩ := u32_div_const_spec 4096 (by decide) (by decide) code
        rw [hq1]; simp only [bind_ok]
        have hq1lt : q1.val < 1048576 := by rw [hq1v]; exact u32_div4096_lt code
        obtain ⟨a, ha, _⟩ := u32_add_const_spec 224 (by decide) q1
          (u32_lt_size_of_le _ (by omega))
        rw [ha]; simp only [bind_ok, lift]
        obtain ⟨out1, hpush1, hlen1⟩ := vec_push_u8_spec out (UScalar.cast .U8 a)
          (usize_add_lt_of_lt _ 4 1 hroom (by decide))
        rw [hpush1]; simp only [bind_ok]
        obtain ⟨q2, hq2, hq2v⟩ := u32_div_const_spec 64 (by decide) (by decide) code
        rw [hq2]; simp only [bind_ok]
        obtain ⟨m2, hm2, hm2v⟩ := u32_mod_const_spec 64 (by decide) (by decide) q2
        rw [hm2]; simp only [bind_ok]
        have hm2lt : m2.val < 64 := by rw [hm2v]; exact u32_mod64_lt q2
        obtain ⟨b, hb, _⟩ := u32_add_const_spec 128 (by decide) m2
          (u32_lt_size_of_le _ (by omega))
        rw [hb]; simp only [bind_ok]
        obtain ⟨out2, hpush2, hlen2⟩ := vec_push_u8_spec out1 (UScalar.cast .U8 b)
          (by rw [hlen1]; exact usize_add_lt_of_lt _ 4 2 hroom (by decide))
        rw [hpush2]; simp only [bind_ok]
        obtain ⟨m3, hm3, hm3v⟩ := u32_mod_const_spec 64 (by decide) (by decide) code
        rw [hm3]; simp only [bind_ok]
        have hm3lt : m3.val < 64 := by rw [hm3v]; exact u32_mod64_lt code
        obtain ⟨c, hc, _⟩ := u32_add_const_spec 128 (by decide) m3
          (u32_lt_size_of_le _ (by omega))
        rw [hc]; simp only [bind_ok]
        exact vec_push_u8_total out2 (UScalar.cast .U8 c)
          (by rw [hlen2, hlen1]; exact usize_add_lt_of_lt _ 4 3 hroom (by decide))
      · rw [ite_eq_right h3]
        obtain ⟨q1, hq1, hq1v⟩ := u32_div_const_spec 262144 (by decide) (by decide) code
        rw [hq1]; simp only [bind_ok]
        have hq1lt : q1.val < 16384 := by rw [hq1v]; exact u32_div262144_lt code
        obtain ⟨a, ha, _⟩ := u32_add_const_spec 240 (by decide) q1
          (u32_lt_size_of_le _ (by omega))
        rw [ha]; simp only [bind_ok, lift]
        obtain ⟨out1, hpush1, hlen1⟩ := vec_push_u8_spec out (UScalar.cast .U8 a)
          (usize_add_lt_of_lt _ 4 1 hroom (by decide))
        rw [hpush1]; simp only [bind_ok]
        obtain ⟨q2, hq2, _⟩ := u32_div_const_spec 4096 (by decide) (by decide) code
        rw [hq2]; simp only [bind_ok]
        obtain ⟨m2, hm2, hm2v⟩ := u32_mod_const_spec 64 (by decide) (by decide) q2
        rw [hm2]; simp only [bind_ok]
        have hm2lt : m2.val < 64 := by rw [hm2v]; exact u32_mod64_lt q2
        obtain ⟨b, hb, _⟩ := u32_add_const_spec 128 (by decide) m2
          (u32_lt_size_of_le _ (by omega))
        rw [hb]; simp only [bind_ok]
        obtain ⟨out2, hpush2, hlen2⟩ := vec_push_u8_spec out1 (UScalar.cast .U8 b)
          (by rw [hlen1]; exact usize_add_lt_of_lt _ 4 2 hroom (by decide))
        rw [hpush2]; simp only [bind_ok]
        obtain ⟨q3, hq3, _⟩ := u32_div_const_spec 64 (by decide) (by decide) code
        rw [hq3]; simp only [bind_ok]
        obtain ⟨m3, hm3, hm3v⟩ := u32_mod_const_spec 64 (by decide) (by decide) q3
        rw [hm3]; simp only [bind_ok]
        have hm3lt : m3.val < 64 := by rw [hm3v]; exact u32_mod64_lt q3
        obtain ⟨c, hc, _⟩ := u32_add_const_spec 128 (by decide) m3
          (u32_lt_size_of_le _ (by omega))
        rw [hc]; simp only [bind_ok]
        obtain ⟨out3, hpush3, hlen3⟩ := vec_push_u8_spec out2 (UScalar.cast .U8 c)
          (by rw [hlen2, hlen1]; exact usize_add_lt_of_lt _ 4 3 hroom (by decide))
        rw [hpush3]; simp only [bind_ok]
        obtain ⟨m4, hm4, hm4v⟩ := u32_mod_const_spec 64 (by decide) (by decide) code
        rw [hm4]; simp only [bind_ok]
        have hm4lt : m4.val < 64 := by rw [hm4v]; exact u32_mod64_lt code
        obtain ⟨d, hd, _⟩ := u32_add_const_spec 128 (by decide) m4
          (u32_lt_size_of_le _ (by omega))
        rw [hd]; simp only [bind_ok]
        exact vec_push_u8_total out3 (UScalar.cast .U8 d)
          (by rw [hlen3, hlen2, hlen1]; simpa [Nat.add_assoc] using hroom)

private theorem match_literal_loop_total (bytes lit : Slice Std.U8) (pos : Std.Usize)
    (hbound : pos.val + lit.val.length ≤ bytes.val.length) :
    ∀ i : Std.Usize, i.val ≤ lit.val.length →
      Total (json.match_literal_loop bytes pos lit i) := by
  classical
  apply loop_total_index
    (fun i => json.match_literal_loop.body bytes pos lit i) (fun i => i) lit.len
    (by intro x; simp [LoopBound.steps])
    (by simpa [usize_size] using lit.bound)
    (fun i => i.val ≤ lit.val.length)
  · intro i hi
    unfold json.match_literal_loop.body
    dsimp only
    by_cases hlt : i < Slice.len lit
    · rw [ite_eq_left hlt]
      have hltv : i.val < lit.val.length := hlt
      have hroomAt : pos.val + i.val < UScalarTy.Usize.size := by
        have hb := bytes.bound
        rw [usize_size] at hb ⊢
        omega
      rw [UScalar.add_of_lt pos i hroomAt]
      simp only [bind_ok]
      have hidx : pos.val + i.val < bytes.val.length := by omega
      rw [Slice.index_usize_of_lt bytes ⟨pos.val + i.val, hroomAt⟩ hidx]
      simp only [bind_ok]
      rw [Slice.index_usize_of_lt lit i hltv]
      simp only [bind_ok]
      let b1 : Std.U8 := bytes.val[pos.val + i.val]'hidx
      let b2 : Std.U8 := lit.val[i.val]'hltv
      by_cases heq : b1 = b2
      · have hbf : (b1 != b2) = false := bne_eq_false_iff_eq.mpr heq
        rw [hbf]
        simp only [Bool.false_eq_true, ite_false]
        have hroom : i.val + 1 < UScalarTy.Usize.size := by
          have hb := lit.bound
          rw [usize_size] at hb ⊢
          omega
        rw [usize_add1_lt i hroom]
        exact ⟨_, rfl⟩
      · have hbt : (b1 != b2) = true := bne_iff_ne.mpr heq
        rw [hbt]
        simp only [ite_true]
        exact ⟨_, rfl⟩
    · rw [ite_eq_right hlt]
      exact ⟨_, rfl⟩
  · intro x y hx hbodyEq
    by_cases hlt : x < Slice.len lit
    · unfold json.match_literal_loop.body at hbodyEq
      dsimp only at hbodyEq
      rw [ite_eq_left hlt] at hbodyEq
      have hltv : x.val < lit.val.length := hlt
      have hroomAt : pos.val + x.val < UScalarTy.Usize.size := by
        have hb := bytes.bound
        rw [usize_size] at hb ⊢
        omega
      rw [UScalar.add_of_lt pos x hroomAt] at hbodyEq
      simp only [bind_ok] at hbodyEq
      have hidx : pos.val + x.val < bytes.val.length := by omega
      rw [Slice.index_usize_of_lt bytes ⟨pos.val + x.val, hroomAt⟩ hidx] at hbodyEq
      simp only [bind_ok] at hbodyEq
      rw [Slice.index_usize_of_lt lit x hltv] at hbodyEq
      simp only [bind_ok] at hbodyEq
      let b1 : Std.U8 := bytes.val[pos.val + x.val]'hidx
      let b2 : Std.U8 := lit.val[x.val]'hltv
      by_cases heq : b1 = b2
      · have hbf : (b1 != b2) = false := bne_eq_false_iff_eq.mpr heq
        rw [hbf] at hbodyEq
        simp only [Bool.false_eq_true, ite_false] at hbodyEq
        have hroom : x.val + 1 < UScalarTy.Usize.size := by
          have hb := lit.bound
          rw [usize_size] at hb ⊢
          omega
        rw [usize_add1_lt x hroom] at hbodyEq
        simp only [bind_ok] at hbodyEq
        injection hbodyEq with hc
        injection hc with hy
        refine ⟨?_, ?_, hlt⟩
        · rw [← hy]; exact Nat.succ_le_of_lt hltv
        · rw [← hy]
      · have hbt : (b1 != b2) = true := bne_iff_ne.mpr heq
        rw [hbt] at hbodyEq
        simp at hbodyEq
    · unfold json.match_literal_loop.body at hbodyEq
      dsimp only at hbodyEq
      rw [ite_eq_right hlt] at hbodyEq
      simp at hbodyEq
  · intro x hx; exact hx

private theorem match_literal_total (bytes lit : Slice Std.U8) (pos : Std.Usize)
    (hroom : pos.val + lit.val.length < UScalarTy.Usize.size) :
    Total (json.match_literal bytes pos lit) := by
  unfold json.match_literal
  dsimp only
  have hroom' : pos.val + (Slice.len lit).val < UScalarTy.Usize.size := by
    simpa using hroom
  rw [UScalar.add_of_lt pos (Slice.len lit) hroom']
  simp only [bind_ok]
  by_cases hgt : (⟨pos.val + (Slice.len lit).val, hroom'⟩ : Std.Usize) > Slice.len bytes
  · rw [ite_eq_left hgt]
    exact ⟨_, rfl⟩
  · rw [ite_eq_right hgt]
    have hle : pos.val + lit.val.length ≤ bytes.val.length := by
      have hnot : ¬ (bytes.val.length < pos.val + lit.val.length) := by
        have hn := hgt
        simp only [Slice.len_val] at hn
        exact hn
      exact Nat.le_of_not_gt hnot
    exact match_literal_loop_total bytes lit pos hle ⟨0, by decide⟩ (by simp)

def ContainerLenLe (B : Nat) : json.Container → Prop
  | json.Container.Array items => items.val.length ≤ B
  | json.Container.Object members _ => members.val.length ≤ B

def StackRoom (B : Nat) (stack : alloc.vec.Vec json.Container) : Prop :=
  ∀ c ∈ stack.val, ContainerLenLe B c

private theorem dropLast_add_one_le {α : Type} {l : List α} (h : l ≠ []) :
    l.dropLast.length + 1 ≤ l.length := by
  rw [List.length_dropLast]
  have := List.length_pos_iff.mpr h
  omega

private theorem attach_spec (stack : alloc.vec.Vec json.Container) (node : Std.Usize)
    (B : Nat) (hstack : StackRoom B stack) (hB : B + 2 < UScalarTy.Usize.size) :
    ∃ (r : core.result.Result (Option Std.Usize) json.Error)
      (stack' : alloc.vec.Vec json.Container),
      json.attach stack node = Result.ok (r, stack') ∧
      StackRoom (B + 1) stack' ∧ stack'.val.length ≤ stack.val.length := by
  classical
  unfold json.attach
  let stack1 : alloc.vec.Vec json.Container :=
    ⟨stack.val.dropLast, by
      rw [List.length_dropLast]
      exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) stack.bound⟩
  have hpop : alloc.vec.Vec.pop stack = Result.ok (stack.val.getLast?, stack1) := by
    simp [alloc.vec.Vec.pop_eq, stack1]
  rw [hpop]
  simp only [bind_ok]
  have hstack1mem : ∀ c ∈ stack1.val, c ∈ stack.val := by
    intro c hc
    have hsub := (List.dropLast_sublist stack.val).subset hc
    exact hsub
  have hstack1room : StackRoom (B + 1) stack1 := by
    intro c hc
    have hc' := hstack c (hstack1mem c hc)
    cases c with
    | Array items => exact Nat.le_trans hc' (Nat.le_succ B)
    | Object members key => exact Nat.le_trans hc' (Nat.le_succ B)
  have hstack1len : stack1.val.length ≤ stack.val.length := by
    simp only [stack1, List.length_dropLast]
    exact Nat.sub_le _ _
  cases hlast : stack.val.getLast? with
  | none =>
    dsimp only
    refine ⟨core.result.Result.Ok (some node), stack1, rfl, hstack1room, hstack1len⟩
  | some parent =>
    dsimp only
    have hmemParent : parent ∈ stack.val := List.mem_of_getLast? hlast
    have hnonempty : stack.val ≠ [] := by
      intro he
      rw [he] at hlast
      simp at hlast
    have hroomStack : stack1.val.length + 1 < UScalarTy.Usize.size := by
      have hlenLt := stack.bound
      rw [usize_size] at hlenLt ⊢
      have hle := dropLast_add_one_le hnonempty
      have hlen : stack1.val.length = stack.val.dropLast.length := rfl
      omega
    cases parent with
    | Array items =>
      dsimp only
      have hitemsLe : items.val.length ≤ B := hstack (json.Container.Array items) hmemParent
      have hroomItems : items.val.length + 1 < UScalarTy.Usize.size := by
        have hs := usize_size_val
        omega
      let items1 : alloc.vec.Vec Std.Usize :=
        ⟨items.val ++ [node], by simpa using hroomItems⟩
      have hpushItems : alloc.vec.Vec.push items node = Result.ok items1 :=
        alloc.vec.Vec.push_of_lt items node hroomItems
      rw [hpushItems]
      simp only [bind_ok]
      have hroomPush : stack1.val.length + 1 < UScalarTy.Usize.size := hroomStack
      let stack2 : alloc.vec.Vec json.Container :=
        ⟨stack1.val ++ [json.Container.Array items1], by simpa using hroomPush⟩
      have hpushStack : alloc.vec.Vec.push stack1 (json.Container.Array items1) =
          Result.ok stack2 := alloc.vec.Vec.push_of_lt stack1 _ hroomPush
      rw [hpushStack]
      refine ⟨core.result.Result.Ok none, stack2, rfl, ?_, ?_⟩
      · intro c hc
        have hc' : c ∈ stack1.val ++ [json.Container.Array items1] := hc
        rcases List.mem_append.mp hc' with hold | hnew
        · exact hstack1room c hold
        · simp only [List.mem_singleton] at hnew
          subst hnew
          show items1.val.length ≤ B + 1
          simp only [items1, List.length_append, List.length_cons, List.length_nil]
          omega
      · change stack2.val.length ≤ stack.val.length
        have hlen : stack2.val.length = stack1.val.length + 1 := by
          simp only [stack2, List.length_append, List.length_cons, List.length_nil]
        have hle := dropLast_add_one_le hnonempty
        have hlen1 : stack1.val.length = stack.val.dropLast.length := rfl
        omega
    | Object members key =>
      dsimp only
      have hmemLe : members.val.length ≤ B := hstack (json.Container.Object members key) hmemParent
      cases key with
      | none =>
        dsimp only
        refine ⟨core.result.Result.Err json.Error.Syntax, stack1, rfl, hstack1room, hstack1len⟩
      | some name1 =>
        dsimp only
        have hroomMembers : members.val.length + 1 < UScalarTy.Usize.size := by
          have hs := usize_size_val
          omega
        let members1 : alloc.vec.Vec (name.Text × Std.Usize) :=
          ⟨members.val ++ [(name1, node)], by simpa using hroomMembers⟩
        have hpushMembers : alloc.vec.Vec.push members (name1, node) = Result.ok members1 :=
          alloc.vec.Vec.push_of_lt members (name1, node) hroomMembers
        rw [hpushMembers]
        simp only [bind_ok]
        have hroomPush : stack1.val.length + 1 < UScalarTy.Usize.size := hroomStack
        let stack2 : alloc.vec.Vec json.Container :=
          ⟨stack1.val ++ [json.Container.Object members1 none], by simpa using hroomPush⟩
        have hpushStack : alloc.vec.Vec.push stack1
            (json.Container.Object members1 none) = Result.ok stack2 :=
          alloc.vec.Vec.push_of_lt stack1 _ hroomPush
        rw [hpushStack]
        refine ⟨core.result.Result.Ok none, stack2, rfl, ?_, ?_⟩
        · intro c hc
          have hc' : c ∈ stack1.val ++ [json.Container.Object members1 none] := hc
          rcases List.mem_append.mp hc' with hold | hnew
          · exact hstack1room c hold
          · simp only [List.mem_singleton] at hnew
            subst hnew
            show members1.val.length ≤ B + 1
            simp only [members1, List.length_append, List.length_cons, List.length_nil]
            omega
        · change stack2.val.length ≤ stack.val.length
          have hlen : stack2.val.length = stack1.val.length + 1 := by
            simp only [stack2, List.length_append, List.length_cons, List.length_nil]
          have hle := dropLast_add_one_le hnonempty
          have hlen1 : stack1.val.length = stack.val.dropLast.length := rfl
          omega

private theorem attach_total (stack : alloc.vec.Vec json.Container) (node : Std.Usize)
    (B : Nat) (hstack : StackRoom B stack) (hB : B + 2 < UScalarTy.Usize.size) :
    Total (json.attach stack node) := by
  obtain ⟨r, stack', h, _, _⟩ := attach_spec stack node B hstack hB
  exact ⟨(r, stack'), h⟩

private theorem scan_digit_body_spec (bytes : Slice Std.U8) (x : Std.Usize)
    (_hx : x.val ≤ bytes.val.length) :
    ∃ flow, json.scan_number_loop0.body bytes x = Result.ok flow ∧
      (match flow with
       | ControlFlow.done y => y = x
       | ControlFlow.cont y => x.val < bytes.val.length ∧ y.val = x.val + 1) := by
  unfold json.scan_number_loop0.body
  dsimp only
  by_cases hlt : x < Slice.len bytes
  · rw [ite_eq_left hlt]
    have hltv : x.val < bytes.val.length := hlt
    rw [Slice.index_usize_of_lt bytes x hltv]
    simp only [bind_ok]
    by_cases hge : (⟨48, by decide⟩ : Std.U8) ≤ bytes.val[x.val]'hltv
    · rw [ite_eq_left hge]
      by_cases hle : bytes.val[x.val]'hltv ≤ (⟨57, by decide⟩ : Std.U8)
      · rw [ite_eq_left hle]
        have hroom : x.val + 1 < UScalarTy.Usize.size := by
          have hb := bytes.bound
          rw [usize_size] at hb ⊢
          omega
        rw [usize_add1_lt x hroom]
        exact ⟨ControlFlow.cont ⟨x.val + 1, hroom⟩, rfl, hlt, rfl⟩
      · rw [ite_eq_right hle]
        exact ⟨ControlFlow.done x, rfl, rfl⟩
    · rw [ite_eq_right hge]
      exact ⟨ControlFlow.done x, rfl, rfl⟩
  · rw [ite_eq_right hlt]
    exact ⟨ControlFlow.done x, rfl, rfl⟩

private theorem scan_number_loop0_spec (bytes : Slice Std.U8) :
    ∀ start pos : Std.Usize, start.val ≤ pos.val → pos.val ≤ bytes.val.length →
      ∃ endp : Std.Usize,
        json.scan_number_loop0 bytes pos = Result.ok endp ∧
        start.val ≤ endp.val ∧ endp.val ≤ bytes.val.length := by
  classical
  intro start pos hlo hhi
  unfold json.scan_number_loop0
  exact loop_total_index_post
    (fun pos => json.scan_number_loop0.body bytes pos) (fun pos => pos) bytes.len
    (by intro x; simp [LoopBound.steps])
    (by simpa [usize_size] using bytes.bound)
    (fun pos => start.val ≤ pos.val ∧ pos.val ≤ bytes.val.length)
    (by
      intro x hx
      obtain ⟨flow, hflow, _⟩ := scan_digit_body_spec bytes x hx.2
      exact ⟨flow, hflow⟩)
    (by
      intro x y hx hbodyEq
      obtain ⟨flow, hflow, hspec⟩ := scan_digit_body_spec bytes x hx.2
      rw [hflow] at hbodyEq
      cases flow with
      | done z => injection hbodyEq with h1; injection h1
      | cont z =>
        injection hbodyEq with h1
        injection h1 with hzy
        obtain ⟨hlt, hz⟩ := hspec
        have hyz : y = z := hzy.symm
        have hxlt := hlt
        refine ⟨⟨Nat.le_trans hx.1 (Nat.le_of_lt ?_), ?_⟩, ?_, hxlt⟩
        · rw [hyz, hz]; exact Nat.lt_succ_self x.val
        · rw [hyz, hz]; exact Nat.succ_le_of_lt hlt
        · rw [hyz, hz])
    (by intro x hx; exact hx.2)
    (fun endp => start.val ≤ endp.val ∧ endp.val ≤ bytes.val.length)
    (by
      intro x y hx hdone
      obtain ⟨flow, hflow, hspec⟩ := scan_digit_body_spec bytes x hx.2
      rw [hflow] at hdone
      cases flow with
      | cont z => injection hdone with h1; injection h1
      | done z =>
        injection hdone with h1
        injection h1 with hzy
        have hz : z = x := hspec
        have hyx : y = x := hzy.symm.trans hz
        rw [hyx]
        exact hx)
    pos ⟨hlo, hhi⟩


private theorem scan_digit_body_eq_1 (bytes : Slice Std.U8) :
    (fun pos => json.scan_number_loop1.body bytes pos) =
    (fun pos => json.scan_number_loop0.body bytes pos) := by
  funext pos
  unfold json.scan_number_loop1.body json.scan_number_loop0.body
  rfl

private theorem scan_number_loop1_spec (bytes : Slice Std.U8) :
    ∀ start pos : Std.Usize, start.val ≤ pos.val → pos.val ≤ bytes.val.length →
      ∃ endp : Std.Usize,
        json.scan_number_loop1 bytes pos = Result.ok endp ∧
        start.val ≤ endp.val ∧ endp.val ≤ bytes.val.length := by
  intro start pos hlo hhi
  unfold json.scan_number_loop1
  rw [scan_digit_body_eq_1 bytes]
  exact scan_number_loop0_spec bytes start pos hlo hhi


private theorem scan_digit_body_eq_2 (bytes : Slice Std.U8) :
    (fun pos => json.scan_number_loop2.body bytes pos) =
    (fun pos => json.scan_number_loop0.body bytes pos) := by
  funext pos
  unfold json.scan_number_loop2.body json.scan_number_loop0.body
  rfl

private theorem scan_number_loop2_spec (bytes : Slice Std.U8) :
    ∀ start pos : Std.Usize, start.val ≤ pos.val → pos.val ≤ bytes.val.length →
      ∃ endp : Std.Usize,
        json.scan_number_loop2 bytes pos = Result.ok endp ∧
        start.val ≤ endp.val ∧ endp.val ≤ bytes.val.length := by
  intro start pos hlo hhi
  unfold json.scan_number_loop2
  rw [scan_digit_body_eq_2 bytes]
  exact scan_number_loop0_spec bytes start pos hlo hhi


private theorem scan_digit_body_eq_3 (bytes : Slice Std.U8) :
    (fun pos => json.scan_number_loop3.body bytes pos) =
    (fun pos => json.scan_number_loop0.body bytes pos) := by
  funext pos
  unfold json.scan_number_loop3.body json.scan_number_loop0.body
  rfl

private theorem scan_number_loop3_spec (bytes : Slice Std.U8) :
    ∀ start pos : Std.Usize, start.val ≤ pos.val → pos.val ≤ bytes.val.length →
      ∃ endp : Std.Usize,
        json.scan_number_loop3 bytes pos = Result.ok endp ∧
        start.val ≤ endp.val ∧ endp.val ≤ bytes.val.length := by
  intro start pos hlo hhi
  unfold json.scan_number_loop3
  rw [scan_digit_body_eq_3 bytes]
  exact scan_number_loop0_spec bytes start pos hlo hhi


private theorem scan_digit_body_eq_4 (bytes : Slice Std.U8) :
    (fun pos => json.scan_number_loop4.body bytes pos) =
    (fun pos => json.scan_number_loop0.body bytes pos) := by
  funext pos
  unfold json.scan_number_loop4.body json.scan_number_loop0.body
  rfl

private theorem scan_number_loop4_spec (bytes : Slice Std.U8) :
    ∀ start pos : Std.Usize, start.val ≤ pos.val → pos.val ≤ bytes.val.length →
      ∃ endp : Std.Usize,
        json.scan_number_loop4 bytes pos = Result.ok endp ∧
        start.val ≤ endp.val ∧ endp.val ≤ bytes.val.length := by
  intro start pos hlo hhi
  unfold json.scan_number_loop4
  rw [scan_digit_body_eq_4 bytes]
  exact scan_number_loop0_spec bytes start pos hlo hhi


private theorem scan_digit_body_eq_5 (bytes : Slice Std.U8) :
    (fun pos => json.scan_number_loop5.body bytes pos) =
    (fun pos => json.scan_number_loop0.body bytes pos) := by
  funext pos
  unfold json.scan_number_loop5.body json.scan_number_loop0.body
  rfl

private theorem scan_number_loop5_spec (bytes : Slice Std.U8) :
    ∀ start pos : Std.Usize, start.val ≤ pos.val → pos.val ≤ bytes.val.length →
      ∃ endp : Std.Usize,
        json.scan_number_loop5 bytes pos = Result.ok endp ∧
        start.val ≤ endp.val ∧ endp.val ≤ bytes.val.length := by
  intro start pos hlo hhi
  unfold json.scan_number_loop5
  rw [scan_digit_body_eq_5 bytes]
  exact scan_number_loop0_spec bytes start pos hlo hhi


private theorem scan_digit_body_eq_6 (bytes : Slice Std.U8) :
    (fun pos => json.scan_number_loop6.body bytes pos) =
    (fun pos => json.scan_number_loop0.body bytes pos) := by
  funext pos
  unfold json.scan_number_loop6.body json.scan_number_loop0.body
  rfl

private theorem scan_number_loop6_spec (bytes : Slice Std.U8) :
    ∀ start pos : Std.Usize, start.val ≤ pos.val → pos.val ≤ bytes.val.length →
      ∃ endp : Std.Usize,
        json.scan_number_loop6 bytes pos = Result.ok endp ∧
        start.val ≤ endp.val ∧ endp.val ≤ bytes.val.length := by
  intro start pos hlo hhi
  unfold json.scan_number_loop6
  rw [scan_digit_body_eq_6 bytes]
  exact scan_number_loop0_spec bytes start pos hlo hhi


private theorem scan_digit_body_eq_7 (bytes : Slice Std.U8) :
    (fun pos => json.scan_number_loop7.body bytes pos) =
    (fun pos => json.scan_number_loop0.body bytes pos) := by
  funext pos
  unfold json.scan_number_loop7.body json.scan_number_loop0.body
  rfl

private theorem scan_number_loop7_spec (bytes : Slice Std.U8) :
    ∀ start pos : Std.Usize, start.val ≤ pos.val → pos.val ≤ bytes.val.length →
      ∃ endp : Std.Usize,
        json.scan_number_loop7 bytes pos = Result.ok endp ∧
        start.val ≤ endp.val ∧ endp.val ≤ bytes.val.length := by
  intro start pos hlo hhi
  unfold json.scan_number_loop7
  rw [scan_digit_body_eq_7 bytes]
  exact scan_number_loop0_spec bytes start pos hlo hhi


private theorem scan_digit_body_eq_8 (bytes : Slice Std.U8) :
    (fun pos => json.scan_number_loop8.body bytes pos) =
    (fun pos => json.scan_number_loop0.body bytes pos) := by
  funext pos
  unfold json.scan_number_loop8.body json.scan_number_loop0.body
  rfl

private theorem scan_number_loop8_spec (bytes : Slice Std.U8) :
    ∀ start pos : Std.Usize, start.val ≤ pos.val → pos.val ≤ bytes.val.length →
      ∃ endp : Std.Usize,
        json.scan_number_loop8 bytes pos = Result.ok endp ∧
        start.val ≤ endp.val ∧ endp.val ≤ bytes.val.length := by
  intro start pos hlo hhi
  unfold json.scan_number_loop8
  rw [scan_digit_body_eq_8 bytes]
  exact scan_number_loop0_spec bytes start pos hlo hhi


private theorem scan_digit_body_eq_9 (bytes : Slice Std.U8) :
    (fun pos => json.scan_number_loop9.body bytes pos) =
    (fun pos => json.scan_number_loop0.body bytes pos) := by
  funext pos
  unfold json.scan_number_loop9.body json.scan_number_loop0.body
  rfl

private theorem scan_number_loop9_spec (bytes : Slice Std.U8) :
    ∀ start pos : Std.Usize, start.val ≤ pos.val → pos.val ≤ bytes.val.length →
      ∃ endp : Std.Usize,
        json.scan_number_loop9 bytes pos = Result.ok endp ∧
        start.val ≤ endp.val ∧ endp.val ≤ bytes.val.length := by
  intro start pos hlo hhi
  unfold json.scan_number_loop9
  rw [scan_digit_body_eq_9 bytes]
  exact scan_number_loop0_spec bytes start pos hlo hhi


private theorem scan_digit_body_eq_10 (bytes : Slice Std.U8) :
    (fun pos => json.scan_number_loop10.body bytes pos) =
    (fun pos => json.scan_number_loop0.body bytes pos) := by
  funext pos
  unfold json.scan_number_loop10.body json.scan_number_loop0.body
  rfl

private theorem scan_number_loop10_spec (bytes : Slice Std.U8) :
    ∀ start pos : Std.Usize, start.val ≤ pos.val → pos.val ≤ bytes.val.length →
      ∃ endp : Std.Usize,
        json.scan_number_loop10 bytes pos = Result.ok endp ∧
        start.val ≤ endp.val ∧ endp.val ≤ bytes.val.length := by
  intro start pos hlo hhi
  unfold json.scan_number_loop10
  rw [scan_digit_body_eq_10 bytes]
  exact scan_number_loop0_spec bytes start pos hlo hhi


private theorem scan_digit_body_eq_11 (bytes : Slice Std.U8) :
    (fun pos => json.scan_number_loop11.body bytes pos) =
    (fun pos => json.scan_number_loop0.body bytes pos) := by
  funext pos
  unfold json.scan_number_loop11.body json.scan_number_loop0.body
  rfl

private theorem scan_number_loop11_spec (bytes : Slice Std.U8) :
    ∀ start pos : Std.Usize, start.val ≤ pos.val → pos.val ≤ bytes.val.length →
      ∃ endp : Std.Usize,
        json.scan_number_loop11 bytes pos = Result.ok endp ∧
        start.val ≤ endp.val ∧ endp.val ≤ bytes.val.length := by
  intro start pos hlo hhi
  unfold json.scan_number_loop11
  rw [scan_digit_body_eq_11 bytes]
  exact scan_number_loop0_spec bytes start pos hlo hhi


private theorem scan_digit_body_eq_12 (bytes : Slice Std.U8) :
    (fun pos => json.scan_number_loop12.body bytes pos) =
    (fun pos => json.scan_number_loop0.body bytes pos) := by
  funext pos
  unfold json.scan_number_loop12.body json.scan_number_loop0.body
  rfl

private theorem scan_number_loop12_spec (bytes : Slice Std.U8) :
    ∀ start pos : Std.Usize, start.val ≤ pos.val → pos.val ≤ bytes.val.length →
      ∃ endp : Std.Usize,
        json.scan_number_loop12 bytes pos = Result.ok endp ∧
        start.val ≤ endp.val ∧ endp.val ≤ bytes.val.length := by
  intro start pos hlo hhi
  unfold json.scan_number_loop12
  rw [scan_digit_body_eq_12 bytes]
  exact scan_number_loop0_spec bytes start pos hlo hhi


private theorem scan_digit_body_eq_13 (bytes : Slice Std.U8) :
    (fun pos => json.scan_number_loop13.body bytes pos) =
    (fun pos => json.scan_number_loop0.body bytes pos) := by
  funext pos
  unfold json.scan_number_loop13.body json.scan_number_loop0.body
  rfl

private theorem scan_number_loop13_spec (bytes : Slice Std.U8) :
    ∀ start pos : Std.Usize, start.val ≤ pos.val → pos.val ≤ bytes.val.length →
      ∃ endp : Std.Usize,
        json.scan_number_loop13 bytes pos = Result.ok endp ∧
        start.val ≤ endp.val ∧ endp.val ≤ bytes.val.length := by
  intro start pos hlo hhi
  unfold json.scan_number_loop13
  rw [scan_digit_body_eq_13 bytes]
  exact scan_number_loop0_spec bytes start pos hlo hhi


private theorem scan_digit_body_eq_14 (bytes : Slice Std.U8) :
    (fun pos => json.scan_number_loop14.body bytes pos) =
    (fun pos => json.scan_number_loop0.body bytes pos) := by
  funext pos
  unfold json.scan_number_loop14.body json.scan_number_loop0.body
  rfl

private theorem scan_number_loop14_spec (bytes : Slice Std.U8) :
    ∀ start pos : Std.Usize, start.val ≤ pos.val → pos.val ≤ bytes.val.length →
      ∃ endp : Std.Usize,
        json.scan_number_loop14 bytes pos = Result.ok endp ∧
        start.val ≤ endp.val ∧ endp.val ≤ bytes.val.length := by
  intro start pos hlo hhi
  unfold json.scan_number_loop14
  rw [scan_digit_body_eq_14 bytes]
  exact scan_number_loop0_spec bytes start pos hlo hhi


private theorem scan_digit_body_eq_15 (bytes : Slice Std.U8) :
    (fun pos => json.scan_number_loop15.body bytes pos) =
    (fun pos => json.scan_number_loop0.body bytes pos) := by
  funext pos
  unfold json.scan_number_loop15.body json.scan_number_loop0.body
  rfl

private theorem scan_number_loop15_spec (bytes : Slice Std.U8) :
    ∀ start pos : Std.Usize, start.val ≤ pos.val → pos.val ≤ bytes.val.length →
      ∃ endp : Std.Usize,
        json.scan_number_loop15 bytes pos = Result.ok endp ∧
        start.val ≤ endp.val ∧ endp.val ≤ bytes.val.length := by
  intro start pos hlo hhi
  unfold json.scan_number_loop15
  rw [scan_digit_body_eq_15 bytes]
  exact scan_number_loop0_spec bytes start pos hlo hhi


private theorem scan_digit_body_eq_16 (bytes : Slice Std.U8) :
    (fun pos => json.scan_number_loop16.body bytes pos) =
    (fun pos => json.scan_number_loop0.body bytes pos) := by
  funext pos
  unfold json.scan_number_loop16.body json.scan_number_loop0.body
  rfl

private theorem scan_number_loop16_spec (bytes : Slice Std.U8) :
    ∀ start pos : Std.Usize, start.val ≤ pos.val → pos.val ≤ bytes.val.length →
      ∃ endp : Std.Usize,
        json.scan_number_loop16 bytes pos = Result.ok endp ∧
        start.val ≤ endp.val ∧ endp.val ≤ bytes.val.length := by
  intro start pos hlo hhi
  unfold json.scan_number_loop16
  rw [scan_digit_body_eq_16 bytes]
  exact scan_number_loop0_spec bytes start pos hlo hhi

private theorem usize_add1_room_of_lt (bytes : Slice Std.U8) (pos : Std.Usize)
    (h : pos.val < bytes.val.length) : pos.val + 1 < UScalarTy.Usize.size := by
  have hb := bytes.bound
  rw [usize_size] at hb ⊢
  omega

private theorem usize_add1_of_lt_len (bytes : Slice Std.U8) (pos : Std.Usize)
    (h : pos < Slice.len bytes) :
    pos + (⟨1, by decide⟩ : Std.Usize) =
      Result.ok ⟨pos.val + 1, usize_add1_room_of_lt bytes pos (by exact h)⟩ := by
  have hv : pos.val < bytes.val.length := h
  exact UScalar.add_of_lt pos (⟨1, by decide⟩ : Std.Usize)
    (usize_add1_room_of_lt bytes pos hv)

private theorem scan_loop_cont_spec {α : Type} (bytes : Slice Std.U8) (pos : Std.Usize)
    (k : Std.Usize → Result α) (Post : α → Prop)
    (hpos : pos.val ≤ bytes.val.length)
    (hk : ∀ endp, pos.val ≤ endp.val → endp.val ≤ bytes.val.length →
      ∃ r, k endp = Result.ok r ∧ Post r) :
    ∃ r : α,
      ((json.scan_number_loop0 bytes pos) >>= k) = Result.ok r ∧ Post r := by
  obtain ⟨endp, hend, hlo, hhi⟩ :=
    scan_number_loop0_spec bytes pos pos (Nat.le_refl _) hpos
  rw [hend]
  simp only [bind_ok]
  exact hk endp hlo hhi

private theorem scan_number_loop1_eq_loop0 (bytes : Slice Std.U8) (pos : Std.Usize) :
    json.scan_number_loop1 bytes pos = json.scan_number_loop0 bytes pos := by
  unfold json.scan_number_loop1 json.scan_number_loop0
  rw [scan_digit_body_eq_1 bytes]

private theorem scan_number_loop2_eq_loop0 (bytes : Slice Std.U8) (pos : Std.Usize) :
    json.scan_number_loop2 bytes pos = json.scan_number_loop0 bytes pos := by
  unfold json.scan_number_loop2 json.scan_number_loop0
  rw [scan_digit_body_eq_2 bytes]

private theorem scan_number_loop3_eq_loop0 (bytes : Slice Std.U8) (pos : Std.Usize) :
    json.scan_number_loop3 bytes pos = json.scan_number_loop0 bytes pos := by
  unfold json.scan_number_loop3 json.scan_number_loop0
  rw [scan_digit_body_eq_3 bytes]

private theorem scan_number_loop4_eq_loop0 (bytes : Slice Std.U8) (pos : Std.Usize) :
    json.scan_number_loop4 bytes pos = json.scan_number_loop0 bytes pos := by
  unfold json.scan_number_loop4 json.scan_number_loop0
  rw [scan_digit_body_eq_4 bytes]

private theorem scan_number_loop5_eq_loop0 (bytes : Slice Std.U8) (pos : Std.Usize) :
    json.scan_number_loop5 bytes pos = json.scan_number_loop0 bytes pos := by
  unfold json.scan_number_loop5 json.scan_number_loop0
  rw [scan_digit_body_eq_5 bytes]

private theorem scan_number_loop6_eq_loop0 (bytes : Slice Std.U8) (pos : Std.Usize) :
    json.scan_number_loop6 bytes pos = json.scan_number_loop0 bytes pos := by
  unfold json.scan_number_loop6 json.scan_number_loop0
  rw [scan_digit_body_eq_6 bytes]

private theorem scan_number_loop7_eq_loop0 (bytes : Slice Std.U8) (pos : Std.Usize) :
    json.scan_number_loop7 bytes pos = json.scan_number_loop0 bytes pos := by
  unfold json.scan_number_loop7 json.scan_number_loop0
  rw [scan_digit_body_eq_7 bytes]

private theorem scan_number_loop8_eq_loop0 (bytes : Slice Std.U8) (pos : Std.Usize) :
    json.scan_number_loop8 bytes pos = json.scan_number_loop0 bytes pos := by
  unfold json.scan_number_loop8 json.scan_number_loop0
  rw [scan_digit_body_eq_8 bytes]

private theorem scan_number_loop9_eq_loop0 (bytes : Slice Std.U8) (pos : Std.Usize) :
    json.scan_number_loop9 bytes pos = json.scan_number_loop0 bytes pos := by
  unfold json.scan_number_loop9 json.scan_number_loop0
  rw [scan_digit_body_eq_9 bytes]

private theorem scan_number_loop10_eq_loop0 (bytes : Slice Std.U8) (pos : Std.Usize) :
    json.scan_number_loop10 bytes pos = json.scan_number_loop0 bytes pos := by
  unfold json.scan_number_loop10 json.scan_number_loop0
  rw [scan_digit_body_eq_10 bytes]

private theorem scan_number_loop11_eq_loop0 (bytes : Slice Std.U8) (pos : Std.Usize) :
    json.scan_number_loop11 bytes pos = json.scan_number_loop0 bytes pos := by
  unfold json.scan_number_loop11 json.scan_number_loop0
  rw [scan_digit_body_eq_11 bytes]

private theorem scan_number_loop12_eq_loop0 (bytes : Slice Std.U8) (pos : Std.Usize) :
    json.scan_number_loop12 bytes pos = json.scan_number_loop0 bytes pos := by
  unfold json.scan_number_loop12 json.scan_number_loop0
  rw [scan_digit_body_eq_12 bytes]

private theorem scan_number_loop13_eq_loop0 (bytes : Slice Std.U8) (pos : Std.Usize) :
    json.scan_number_loop13 bytes pos = json.scan_number_loop0 bytes pos := by
  unfold json.scan_number_loop13 json.scan_number_loop0
  rw [scan_digit_body_eq_13 bytes]

private theorem scan_number_loop14_eq_loop0 (bytes : Slice Std.U8) (pos : Std.Usize) :
    json.scan_number_loop14 bytes pos = json.scan_number_loop0 bytes pos := by
  unfold json.scan_number_loop14 json.scan_number_loop0
  rw [scan_digit_body_eq_14 bytes]

private theorem scan_number_loop15_eq_loop0 (bytes : Slice Std.U8) (pos : Std.Usize) :
    json.scan_number_loop15 bytes pos = json.scan_number_loop0 bytes pos := by
  unfold json.scan_number_loop15 json.scan_number_loop0
  rw [scan_digit_body_eq_15 bytes]

private theorem scan_number_loop16_eq_loop0 (bytes : Slice Std.U8) (pos : Std.Usize) :
    json.scan_number_loop16 bytes pos = json.scan_number_loop0 bytes pos := by
  unfold json.scan_number_loop16 json.scan_number_loop0
  rw [scan_digit_body_eq_16 bytes]


theorem json_hex4_total (bytes : Slice Std.U8) (pos : Std.Usize)
    (hroom : pos.val + 4 < UScalarTy.Usize.size) :
    Total (json.hex4 bytes pos) :=
  hex4_total bytes pos hroom

theorem json_push_utf8_total (out : alloc.vec.Vec Std.U8) (code : Std.U32)
    (hroom : out.val.length + 4 < UScalarTy.Usize.size) :
    Total (json.push_utf8 out code) :=
  push_utf8_total_room out code hroom

theorem json_match_literal_total (bytes lit : Slice Std.U8) (pos : Std.Usize)
    (hroom : pos.val + lit.val.length < UScalarTy.Usize.size) :
    Total (json.match_literal bytes pos lit) :=
  match_literal_total bytes lit pos hroom

theorem json_attach_total (stack : alloc.vec.Vec json.Container) (node : Std.Usize)
    (B : Nat) (hstack : StackRoom B stack) (hB : B + 2 < UScalarTy.Usize.size) :
    Total (json.attach stack node) :=
  attach_total stack node B hstack hB

theorem json_scan_number_loop0_bounded (bytes : Slice Std.U8)
    (start pos : Std.Usize) (hlo : start.val ≤ pos.val)
    (hhi : pos.val ≤ bytes.val.length) :
    ∃ endp : Std.Usize,
      json.scan_number_loop0 bytes pos = Result.ok endp ∧
      start.val ≤ endp.val ∧ endp.val ≤ bytes.val.length :=
  scan_number_loop0_spec bytes start pos hlo hhi

end AuthzProof.RequestJsonComplete
