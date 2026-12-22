module
public import AuthzProof.JsonParse
public import AuthzProof.JsonNumber

/-! Exact laws for the generated raw JSON number scan. -/

@[expose] public section
open Aeneas.Bounded authz
open core.slice.iter

namespace AuthzProof.RequestJsonParserComplete

private theorem usize_size_val : UScalarTy.Usize.size = 18446744073709551616 := by decide

private theorem usize_add1_room_of_lt_len (bytes : Slice Std.U8) (pos : Std.Usize)
    (h : pos.val < bytes.val.length) : pos.val + 1 < UScalarTy.Usize.size := by
  have hb := bytes.bound
  rw [usize_size_val] at hb ⊢
  omega

private theorem u8_lt_iff (a b : Std.U8) : (a < b) ↔ a.val < b.val := Iff.rfl
private theorem u8_le_iff (a b : Std.U8) : (a ≤ b) ↔ a.val ≤ b.val := Iff.rfl
private theorem u8_eq_iff (a b : Std.U8) : (a = b) ↔ a.val = b.val :=
  ⟨congrArg UScalar.val, UScalar.val_inj⟩

def IsDigit (b : Std.U8) : Prop := 48 ≤ b.val ∧ b.val ≤ 57

def IsMinus (b : Std.U8) : Prop := b.val = 45
def IsPlus (b : Std.U8) : Prop := b.val = 43
def IsDot (b : Std.U8) : Prop := b.val = 46
def IsExp (b : Std.U8) : Prop := b.val = 101 ∨ b.val = 69

private theorem isDigit_eq (b : Std.U8) :
    (b ≥ (⟨48, by decide⟩ : Std.U8) ∧ b ≤ (⟨57, by decide⟩ : Std.U8)) ↔ IsDigit b :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

def DigitsBetween (bytes : List Std.U8) (lo hi : Nat) : Prop :=
  lo ≤ hi ∧ hi ≤ bytes.length ∧
  ∀ i b, bytes[i]? = some b → lo ≤ i → i < hi → IsDigit b

def StopsNonDigit (bytes : List Std.U8) (i : Nat) : Prop :=
  ∀ b, bytes[i]? = some b → ¬ IsDigit b

def DigitRun (bytes : List Std.U8) (lo hi : Nat) : Prop :=
  lo ≤ hi ∧ hi ≤ bytes.length ∧
  (∀ i b, bytes[i]? = some b → lo ≤ i → i < hi → IsDigit b) ∧
  StopsNonDigit bytes hi

private theorem digitRun_unique {bytes : List Std.U8} {lo hi1 hi2 : Nat}
    (h1 : DigitRun bytes lo hi1) (h2 : DigitRun bytes lo hi2) : hi1 = hi2 := by
  by_cases heq : hi1 = hi2
  · exact heq
  · rcases Nat.lt_or_gt_of_ne heq with hlt | hgt
    · have hltLen : hi1 < bytes.length := Nat.lt_of_lt_of_le hlt h2.2.1
      have hsome : bytes[hi1]? = some bytes[hi1] := List.getElem?_eq_getElem hltLen
      have hd := h2.2.2.1 hi1 bytes[hi1] hsome h1.1 hlt
      have hs := h1.2.2.2 bytes[hi1] hsome
      exact absurd hd (hs)
    · have hltLen : hi2 < bytes.length := Nat.lt_of_lt_of_le hgt h1.2.1
      have hsome : bytes[hi2]? = some bytes[hi2] := List.getElem?_eq_getElem hltLen
      have hd := h1.2.2.1 hi2 bytes[hi2] hsome h2.1 hgt
      have hs := h2.2.2.2 bytes[hi2] hsome
      exact absurd hd (hs)

private theorem scan0_body_spec (bytes : Slice Std.U8) (pos : Std.Usize) :
    ∃ flow, json.scan_number_loop0.body bytes pos = Result.ok flow ∧
      ((∃ next : Std.Usize,
          flow = ControlFlow.cont next ∧
          pos.val < bytes.val.length ∧
          next.val = pos.val + 1 ∧
          ∃ b, bytes.val[pos.val]? = some b ∧ IsDigit b) ∨
       (flow = ControlFlow.done pos ∧
          (bytes.val.length ≤ pos.val ∨
            ∃ b, bytes.val[pos.val]? = some b ∧ ¬ IsDigit b))) := by
  unfold json.scan_number_loop0.body
  dsimp only
  by_cases hlt : pos < Slice.len bytes
  · rw [ite_eq_left hlt]
    have hltv : pos.val < bytes.val.length := ShapeBound.below.mp hlt
    rw [Slice.index_usize_of_lt bytes pos hltv]
    have hsome : bytes.val[pos.val]? = some bytes.val[pos.val] :=
      List.getElem?_eq_getElem hltv
    simp only [bind_ok]
    by_cases hge : (⟨48, by decide⟩ : Std.U8) ≤ bytes.val[pos.val]'hltv
    · rw [ite_eq_left hge]
      by_cases hle : bytes.val[pos.val]'hltv ≤ (⟨57, by decide⟩ : Std.U8)
      · rw [ite_eq_left hle]
        have hroom := usize_add1_room_of_lt_len bytes pos hltv
        rw [UScalar.add_of_lt pos (⟨1, by decide⟩ : Std.Usize) hroom]
        refine ⟨ControlFlow.cont ⟨pos.val + 1, hroom⟩, rfl, ?_⟩
        left
        refine ⟨⟨pos.val + 1, hroom⟩, rfl, hltv, rfl, bytes.val[pos.val], hsome, ?_⟩
        exact (isDigit_eq _).mp ⟨hge, hle⟩
      · rw [ite_eq_right hle]
        refine ⟨ControlFlow.done pos, rfl, ?_⟩
        right
        refine ⟨rfl, Or.inr ⟨bytes.val[pos.val], hsome, ?_⟩⟩
        intro hd
        exact hle hd.2
    · rw [ite_eq_right hge]
      refine ⟨ControlFlow.done pos, rfl, ?_⟩
      right
      refine ⟨rfl, Or.inr ⟨bytes.val[pos.val], hsome, ?_⟩⟩
      intro hd
      exact hge hd.1
  · rw [ite_eq_right hlt]
    refine ⟨ControlFlow.done pos, rfl, ?_⟩
    right
    refine ⟨rfl, Or.inl ?_⟩
    have hge : bytes.val.length ≤ pos.val := by
      have hnot : ¬ pos.val < bytes.val.length := mt ShapeBound.below.mpr hlt
      omega
    omega

private theorem scan0_runs_exact (bytes : Slice Std.U8) (start : Std.Usize) :
    ∀ pos n r, start.val ≤ pos.val → pos.val ≤ bytes.val.length →
      DigitsBetween bytes.val start.val pos.val →
      Runs (fun p => json.scan_number_loop0.body bytes p) pos n r →
      ∀ endp, r = Result.ok endp → DigitRun bytes.val start.val endp.val := by
  intro pos n r hst hbound hdigits run
  induction run with
  | @done x y hbody =>
    intro endp heq
    injection heq with heq
    subst heq
    obtain ⟨flow, hflow, hspec⟩ := scan0_body_spec bytes x
    have hflowEq : flow = ControlFlow.done y := by
      injection hflow.symm.trans hbody
    subst hflowEq
    rcases hspec with ⟨next, hc, _⟩ | ⟨hdone, hstop⟩
    · cases hc
    · injection hdone with hy
      subst hy
      refine ⟨hdigits.1, hdigits.2.1, hdigits.2.2, ?_⟩
      intro b hb hdigit
      rcases hstop with hend | ⟨b', hb', hnot⟩
      · rw [List.getElem?_eq_none hend] at hb
        cases hb
      · rw [hb'] at hb
        injection hb with hbeq
        subst hbeq
        exact hnot hdigit
  | @cont x x' n r hbody rest ih =>
    intro endp heq
    obtain ⟨flow, hflow, hspec⟩ := scan0_body_spec bytes x
    have hflowEq : flow = ControlFlow.cont x' := by
      injection hflow.symm.trans hbody
    subst hflowEq
    rcases hspec with ⟨next, hc, hlt, hval, b, hb, hdig⟩ | ⟨hdone, _⟩
    · injection hc with hnext
      subst hnext
      refine ih (by omega) (by omega) ⟨by omega, by omega, ?_⟩ endp heq
      intro i b' hbi hi hilt
      by_cases hix : i < x.val
      · exact hdigits.2.2 i b' hbi hi hix
      · have hixeq : i = x.val := by omega
        subst hixeq
        rw [hb] at hbi
        injection hbi with hbeq
        subst hbeq
        exact hdig
    · cases hdone
  | fail hbody =>
    intro endp heq
    cases heq

theorem scan_number_loop0_exact (bytes : Slice Std.U8) (pos : Std.Usize)
    (hpos : pos.val ≤ bytes.val.length) :
    ∃ endp : Std.Usize,
      json.scan_number_loop0 bytes pos = Result.ok endp ∧
      DigitRun bytes.val pos.val endp.val := by
  obtain ⟨endp, hloop, _, _⟩ :=
    JsonScanBound.scan_number_loop0_spec bytes pos hpos
  have hiter : iterate (fun p => json.scan_number_loop0.body bytes p)
      (LoopBound.steps pos) pos = Result.ok endp := by
    unfold json.scan_number_loop0 at hloop
    unfold loop at hloop
    exact hloop
  obtain ⟨n, _, run⟩ := iterate_sound hiter (by simp)
  exact ⟨endp, hloop, scan0_runs_exact bytes pos pos n (Result.ok endp)
    (Nat.le_refl _) hpos ⟨Nat.le_refl _, hpos, fun i b _ hi hilt => by omega⟩ run endp rfl⟩

/-- The first digit loop stops at `endp` exactly when `endp` ends the maximal
    digit run from `pos`. -/
theorem scan_number_loop0_iff (bytes : Slice Std.U8) (pos endp : Std.Usize)
    (hpos : pos.val ≤ bytes.val.length) :
    json.scan_number_loop0 bytes pos = Result.ok endp ↔
      DigitRun bytes.val pos.val endp.val := by
  obtain ⟨found, hloop, hrun⟩ := scan_number_loop0_exact bytes pos hpos
  constructor
  · intro h
    rw [hloop] at h
    injection h with h
    subst h
    exact hrun
  · intro h
    rw [hloop, UScalar.val_inj (digitRun_unique hrun h)]

theorem scan_number_loop1_eq_loop0 (bytes : Slice Std.U8) (pos : Std.Usize) :
    json.scan_number_loop1 bytes pos = json.scan_number_loop0 bytes pos := by
  unfold json.scan_number_loop1 json.scan_number_loop0
  rfl

/-- The number scan always returns, and its result describes all possible
    readings of a number at the cursor. -/
theorem number_exact (bytes : Slice Std.U8) (start : Std.Usize)
    (inside : start.val ≤ bytes.val.length) :
    ∃ r, json.scan_number bytes start = .ok r ∧
      ∀ rest, JsonRules.Number (bytes.val.drop start.val) rest ↔
        ∃ stop, r = .Ok stop ∧ bytes.val.drop stop.val = rest := by
  obtain ⟨r, eq, _⟩ := JsonScanNumber.scan_number_spec bytes start inside
  have spec := Triple.of_ok (JsonRules.number_any bytes start) trivial eq
  refine ⟨r, eq, fun rest => ?_⟩
  cases r with
  | Err e => simp only [JsonRules.Scanned, JsonRules.NoNumber, JsonRules.Never] at spec; simp [spec rest]
  | Ok j =>
    obtain ⟨_, _, found⟩ := spec
    constructor
    · rintro ⟨a, b, c, sign, whole, frac, exp⟩
      obtain ⟨a', b', c', sign', whole', frac', exp'⟩ := found
      cases sign.unique sign'
      cases whole.unique whole'
      cases frac.unique frac'
      exact ⟨j, rfl, exp'.unique exp⟩
    · rintro ⟨_, h, rfl⟩
      cases h
      exact found

end AuthzProof.RequestJsonParserComplete
