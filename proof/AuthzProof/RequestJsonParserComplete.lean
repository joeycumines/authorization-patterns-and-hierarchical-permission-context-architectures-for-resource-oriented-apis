module
public import AuthzProof.RequestJsonComplete
public import AuthzProof.Utf8

/-! Complete laws for the raw JSON parser (`json.parse`, `json.scan_number`,
    `json.parse_string` and `json.parse_loop`) over all input bytes. -/

@[expose] public section
open Aeneas.Bounded authz
open core.slice.iter
open AuthzProof.RequestTotalLaws
open AuthzProof.RequestJsonComplete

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
      have hd := h2.2.2.1 hi1 bytes[hi1] hsome (by omega) hlt
      have hs := h1.2.2.2 bytes[hi1] hsome
      exact absurd hd (hs)
    · have hltLen : hi2 < bytes.length := Nat.lt_of_lt_of_le hgt h1.2.1
      have hsome : bytes[hi2]? = some bytes[hi2] := List.getElem?_eq_getElem hltLen
      have hd := h1.2.2.1 hi2 bytes[hi2] hsome (by omega) hgt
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
    have hltv : pos.val < bytes.val.length := hlt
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
      have hnot : ¬ pos.val < bytes.val.length := hlt
      omega
    omega

private theorem scan0_runs_exact (bytes : Slice Std.U8) (start : Std.Usize) :
    ∀ pos n r, start.val ≤ pos.val → pos.val ≤ bytes.val.length →
      DigitsBetween bytes.val start.val pos.val →
      Runs (fun p => json.scan_number_loop0.body bytes p) pos n r →
      ∀ endp, r = Result.ok endp → DigitRun bytes.val start.val endp.val := by
  intro pos n r hst hbound hdigits run
  revert endp
  induction run with
  | done hbody =>
    intro endp heq
    obtain ⟨flow, hflow, hspec⟩ := scan0_body_spec bytes pos
    have hdEq : flow = ControlFlow.done pos := by
      have h1 : Result.ok flow = Result.ok (ControlFlow.done _) := by
        rw [← hflow, hbody]
      injection h1 with h2
      rcases hspec with ⟨next, hc, _, _, _, _, _⟩ | ⟨hdone, _⟩
      · rw [h1] at hc; cases hc
      · rw [h1]; exact hdone
    have heq' : Result.ok (ControlFlow.done pos) = Result.ok endp := by
      rw [← hdEq, ← hbody, hflow]
    injection heq' with h2
    injection h2 with h2'
    subst h2'
    rcases hspec with ⟨next, hc, _, _, _, _, _⟩ | ⟨hdone, hstop⟩
    · rw [hdEq] at hc; cases hc
    · refine ⟨hst, hbound, ?_, ?_⟩
      · obtain ⟨hle, hlen, hd⟩ := hdigits
        exact ⟨hle, hlen, hd⟩
      · intro b hb hdigit
        rcases hstop with hend | ⟨b', hb', hnot⟩
        · have hnone : bytes.val[pos.val]? = none := List.getElem?_eq_none (by omega)
          rw [hnone] at hb
          cases hb
        · rw [hb'] at hb
          injection hb with hbeq
          subst hbeq
          exact hnot hdigit
  | cont hbody rest ih =>
    intro endp heq
    obtain ⟨flow, hflow, hspec⟩ := scan0_body_spec bytes pos
    have hcEq : flow = ControlFlow.cont _ := by
      have h1 : Result.ok flow = Result.ok (ControlFlow.cont _) := by
        rw [← hflow, hbody]
      injection h1 with h2
      rcases hspec with ⟨next, hc, _, _, _, _, _⟩ | ⟨hdone, _⟩
      · rw [h2]; exact hc
      · rw [h2] at hdone; cases hdone
    rcases hspec with ⟨next, hc, hlt, hval, b, hb, hdig⟩ | ⟨hdone, _⟩
    · have hnextEq : _ = next := by
        have h1 : Result.ok flow = Result.ok (ControlFlow.cont _) := by
          rw [← hflow, hbody]
        injection h1 with h2
        injection h2 with h3
        rw [hc] at h3
        injection h3
      -- substitute the continuation state
      have hbodyNext : json.scan_number_loop0.body bytes next = Result.ok (ControlFlow.cont _) := by
        -- hbody states body pos = cont state; rewrite pos? use hval relation with state=next
        rw [← hnextEq]
        exact hbody
      have hstep : json.scan_number_loop0.body bytes pos = Result.ok (ControlFlow.cont next) := by
        rw [hflow, hc]
      have hrest : Runs (fun p => json.scan_number_loop0.body bytes p) next _
          (Result.ok endp) := by
        -- rest is on the state from hbody, which equals next
        have hnextState : next = _ := hnextEq.symm
        -- easier: use hbody to identify state
        convert rest using 1
        · exact hnextEq.symm
      have hnextBound : next.val ≤ bytes.val.length := by
        rw [hval]; exact Nat.succ_le_of_lt hlt
      have hnextDigits : DigitsBetween bytes.val start.val next.val := by
        obtain ⟨hle, hlen, hd⟩ := hdigits
        refine ⟨?_, hnextBound, ?_⟩
        · rw [hval]; omega
        · intro i b' hbi hi hilt
          by_cases hix : i < pos.val
          · exact hd i b' hbi hi hix
          · have hixeq : i = pos.val := by rw [hval] at hilt; omega
            subst hixeq
            have hsome := List.getElem?_eq_getElem hlt
            rw [hsome] at hbi
            injection hbi with hbeq
            subst hbeq
            exact hdig
      apply ih (start := start)
      · rw [hval]; omega
      · exact hnextBound
      · exact hnextDigits
      · exact hrest
    · rw [hbody] at hdone; cases hdone
  | fail hbody =>
    intro endp heq
    have : Result.fail _ = Result.ok endp := heq.symm
    cases this

private theorem scan_number_loop0_exact (bytes : Slice Std.U8) :
    ∀ start pos : Std.Usize, start.val ≤ pos.val → pos.val ≤ bytes.val.length →
      ∃ endp : Std.Usize,
        json.scan_number_loop0 bytes pos = Result.ok endp ∧
        DigitRun bytes.val start.val endp.val := by
  intro start pos hlo hhi
  obtain ⟨endp, hloop, hle, hend⟩ :=
    json_scan_number_loop0_bounded bytes start pos hlo hhi
  have hiter : iterate (fun p => json.scan_number_loop0.body bytes p)
      (LoopBound.steps pos) pos = Result.ok endp := by
    unfold json.scan_number_loop0 at hloop
    unfold loop at hloop
    exact hloop
  obtain ⟨n, hn, run⟩ := iterate_sound hiter (by simp)
  have hres := scan0_runs_exact bytes start pos n (Result.ok endp)
    hlo hhi ⟨Nat.le_refl _, hhi, fun i b _ hi hilt => by omega⟩ run endp rfl
  exact ⟨endp, hloop, hres⟩

-- All translated digit loops are extensionally the same loop.
private theorem scan_number_loop1_eq_loop0 (bytes : Slice Std.U8) (pos : Std.Usize) :
    json.scan_number_loop1 bytes pos = json.scan_number_loop0 bytes pos := by
  unfold json.scan_number_loop1 json.scan_number_loop0
  congr 1
  funext x
  unfold json.scan_number_loop1.body json.scan_number_loop0.body
  rfl

end AuthzProof.RequestJsonParserComplete
