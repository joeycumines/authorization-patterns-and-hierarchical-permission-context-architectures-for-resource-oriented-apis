module
public import AuthzProof.JsonScanBound

/-! Totality and strict-progress bound for `json.scan_number` on the fresh
    translation (`Generated.lean`).

    For any byte slice `bytes` and cursor `start ≤ bytes.val.length`:
    `json.scan_number bytes start` always terminates with `.ok r` (never
    panics or overflows), and whenever `r = .Ok endPos`, we have
    `start.val < endPos.val ∧ endPos.val ≤ bytes.val.length`. -/

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.JsonScanNumber
open AuthzProof.JsonScanBound

/-- Specification predicate for `json.scan_number` sub-expressions:
    terminating result, and any `.Ok endPos` strictly advances within `bytes`. -/
private def ScanOk (bytes : Slice Std.U8) (start : Std.Usize)
    (res : Result (core.result.Result Std.Usize json.Error)) : Prop :=
  ∃ r, res = .ok r ∧ ∀ endPos, r = .Ok endPos →
    start.val < endPos.val ∧ endPos.val ≤ bytes.val.length

private theorem scanOk_err {bytes : Slice Std.U8} {start : Std.Usize} {e : json.Error} :
    ScanOk bytes start (.ok (.Err e)) :=
  ⟨.Err e, rfl, fun _ h => by cases h⟩

private theorem scanOk_ok {bytes : Slice Std.U8} {start endPos : Std.Usize}
    (hlt : start.val < endPos.val) (hle : endPos.val ≤ bytes.val.length) :
    ScanOk bytes start (.ok (.Ok endPos)) :=
  ⟨.Ok endPos, rfl, fun _ h => by cases h; exact ⟨hlt, hle⟩⟩

private theorem scanOk_ite {bytes : Slice Std.U8} {start : Std.Usize}
    {p : Prop} [Decidable p]
    {x y : Result (core.result.Result Std.Usize json.Error)}
    (hx : p → ScanOk bytes start x) (hy : ¬ p → ScanOk bytes start y) :
    ScanOk bytes start (if p then x else y) := by
  by_cases hp : p
  · simpa [hp] using hx hp
  · simpa [hp] using hy hp

private theorem scanOk_index {bytes : Slice Std.U8} {start cur : Std.Usize}
    (hlt : cur.val < bytes.val.length)
    {k : Std.U8 → Result (core.result.Result Std.Usize json.Error)}
    (hk : ScanOk bytes start (k bytes.val[cur.val])) :
    ScanOk bytes start (Slice.index_usize bytes cur >>= k) := by
  rw [Slice.index_usize_of_lt bytes cur hlt, bind_ok]
  exact hk

private theorem scanOk_add1 {bytes : Slice Std.U8} {start cur : Std.Usize}
    (hlt : cur.val < bytes.val.length)
    {k : Std.Usize → Result (core.result.Result Std.Usize json.Error)}
    (hk : ∀ next : Std.Usize, next.val = cur.val + 1 → next.val ≤ bytes.val.length →
      ScanOk bytes start (k next)) :
    ScanOk bytes start ((cur + (⟨1, by decide⟩ : Std.Usize)) >>= k) := by
  have hfit : cur.val + 1 < UScalarTy.Usize.size := by
    have := bytes.bound; omega
  let next : Std.Usize := ⟨cur.val + 1, hfit⟩
  have hadd : cur + (⟨1, by decide⟩ : Std.Usize) = Result.ok next :=
    UScalar.add_of_lt cur _ hfit
  rw [hadd, bind_ok]
  exact hk next rfl (by change cur.val + 1 ≤ bytes.val.length; omega)

private theorem scanOk_loop {bytes : Slice Std.U8} {start cur : Std.Usize}
    {m : Result Std.Usize}
    (hm : ∃ r, m = .ok r ∧ cur.val ≤ r.val ∧ r.val ≤ bytes.val.length)
    {k : Std.Usize → Result (core.result.Result Std.Usize json.Error)}
    (hk : ∀ r : Std.Usize, cur.val ≤ r.val → r.val ≤ bytes.val.length →
      ScanOk bytes start (k r)) :
    ScanOk bytes start (m >>= k) := by
  obtain ⟨r, hr, h1, h2⟩ := hm
  rw [hr, bind_ok]
  exact hk r h1 h2

private theorem scanOk_bind_ok {bytes : Slice Std.U8} {start : Std.Usize} {α : Type}
    (a : α) {k : α → Result (core.result.Result Std.Usize json.Error)}
    (hk : ScanOk bytes start (k a)) :
    ScanOk bytes start (Result.ok a >>= k) := by
  rw [bind_ok]; exact hk

private theorem scanOk_ite_len {bytes : Slice Std.U8} {start a : Std.Usize}
    {x y : Result (core.result.Result Std.Usize json.Error)}
    (hx : a.val < bytes.val.length → ScanOk bytes start x)
    (hy : ¬ a.val < bytes.val.length → ScanOk bytes start y) :
    ScanOk bytes start (if a < Slice.len bytes then x else y) := by
  by_cases h : a.val < bytes.val.length
  · rw [ite_eq_left (show a < Slice.len bytes from ShapeBound.below.mpr h)];exact hx h
  · rw [ite_eq_right (show ¬ a < Slice.len bytes from mt ShapeBound.below.mp h)];exact hy h

private theorem scanOk_ite_ge_len {bytes : Slice Std.U8} {start a : Std.Usize}
    {x y : Result (core.result.Result Std.Usize json.Error)}
    (hx : a.val ≥ bytes.val.length → ScanOk bytes start x)
    (hy : a.val < bytes.val.length → ScanOk bytes start y) :
    ScanOk bytes start (if a >= Slice.len bytes then x else y) := by
  by_cases h : a.val ≥ bytes.val.length
  · rw [ite_eq_left (show a ≥ Slice.len bytes by rw [← bytes.len_val] at h;exact h)];exact hx h
  · rw [ite_eq_right (show ¬ a ≥ Slice.len bytes by rw [← bytes.len_val] at h;exact h)]
    exact hy (by omega)

private theorem scanOk_bind_ite_len {bytes : Slice Std.U8} {start a : Std.Usize} {α : Type}
    {x y : Result α} {k : α → Result (core.result.Result Std.Usize json.Error)}
    (hx : a.val < bytes.val.length → ScanOk bytes start (x >>= k))
    (hy : ¬ a.val < bytes.val.length → ScanOk bytes start (y >>= k)) :
    ScanOk bytes start ((if a < Slice.len bytes then x else y) >>= k) := by
  by_cases h : a.val < bytes.val.length
  · rw [ite_eq_left (show a < Slice.len bytes from ShapeBound.below.mpr h)];exact hx h
  · rw [ite_eq_right (show ¬ a < Slice.len bytes from mt ShapeBound.below.mp h)];exact hy h

private theorem scanOk_ite_lt {bytes : Slice Std.U8} {start a b : Std.Usize}
    {x y : Result (core.result.Result Std.Usize json.Error)}
    (hx : a.val < b.val → ScanOk bytes start x)
    (hy : ¬ a.val < b.val → ScanOk bytes start y) :
    ScanOk bytes start (if a < b then x else y) := by
  by_cases h : a.val < b.val
  · simpa [show a < b from h] using hx h
  · simpa [show ¬ a < b from h] using hy h

private theorem scanOk_bind_ite {bytes : Slice Std.U8} {start : Std.Usize}
    {p : Prop} [Decidable p] {α : Type}
    {x y : Result α} {k : α → Result (core.result.Result Std.Usize json.Error)}
    (hx : p → ScanOk bytes start (x >>= k))
    (hy : ¬ p → ScanOk bytes start (y >>= k)) :
    ScanOk bytes start ((if p then x else y) >>= k) := by
  by_cases hp : p
  · simpa [hp] using hx hp
  · simpa [hp] using hy hp

set_option maxHeartbeats 2000000 in
/-- Universal totality and strict-progress bound for `json.scan_number`. -/
theorem scan_number_spec (bytes : Slice Std.U8) (start : Std.Usize)
    (hstart : start.val ≤ bytes.val.length) :
    ∃ r, json.scan_number bytes start = .ok r ∧
      ∀ endPos, r = .Ok endPos →
        start.val < endPos.val ∧ endPos.val ≤ bytes.val.length := by
  change ScanOk bytes start (json.scan_number bytes start)
  unfold json.scan_number
  repeat' first
    | exact scanOk_err
    | exact scanOk_ok (by omega) (by omega)
    | (apply scanOk_ite_len)
    | (apply scanOk_ite_ge_len)
    | (apply scanOk_ite_lt)
    | (apply scanOk_ite)
    | (apply scanOk_index (by omega))
    | (apply scanOk_add1 (by omega); intro _ _ _)
    | (apply scanOk_loop (scan_number_loop0_spec bytes _ (by omega)); intro _ _ _)
    | (apply scanOk_loop (scan_number_loop1_spec bytes _ (by omega)); intro _ _ _)
    | (apply scanOk_loop (scan_number_loop2_spec bytes _ (by omega)); intro _ _ _)
    | (apply scanOk_loop (scan_number_loop3_spec bytes _ (by omega)); intro _ _ _)
    | (apply scanOk_loop (scan_number_loop4_spec bytes _ (by omega)); intro _ _ _)
    | (apply scanOk_loop (scan_number_loop5_spec bytes _ (by omega)); intro _ _ _)
    | (apply scanOk_loop (scan_number_loop6_spec bytes _ (by omega)); intro _ _ _)
    | (apply scanOk_loop (scan_number_loop7_spec bytes _ (by omega)); intro _ _ _)
    | (apply scanOk_loop (scan_number_loop8_spec bytes _ (by omega)); intro _ _ _)
    | (apply scanOk_loop (scan_number_loop9_spec bytes _ (by omega)); intro _ _ _)
    | (apply scanOk_loop (scan_number_loop10_spec bytes _ (by omega)); intro _ _ _)
    | (apply scanOk_loop (scan_number_loop11_spec bytes _ (by omega)); intro _ _ _)
    | (apply scanOk_loop (scan_number_loop12_spec bytes _ (by omega)); intro _ _ _)
    | (apply scanOk_loop (scan_number_loop13_spec bytes _ (by omega)); intro _ _ _)
    | (apply scanOk_loop (scan_number_loop14_spec bytes _ (by omega)); intro _ _ _)
    | (apply scanOk_loop (scan_number_loop15_spec bytes _ (by omega)); intro _ _ _)
    | (apply scanOk_loop (scan_number_loop16_spec bytes _ (by omega)); intro _ _ _)
    | (apply scanOk_bind_ite_len)
    | (apply scanOk_bind_ite)
    | (rw [bind_ok])
    | (simp only [↓reduceIte])
    | (intro _)
    | (split)

#print axioms scan_number_spec

end AuthzProof.JsonScanNumber
