module
public import AuthzProof.GatewaySchemaComplete
public import AuthzProof.GatewaySchemaParseFull
public import AuthzProof.GatewaySchemaParseFinal
public import AuthzProof.GatewaySchemaParseExact
public import AuthzProof.GatewayTemplateExact

/-! Bridge between exact `find_byte` outcomes and the independent first-`=` split,
and exact template-part parsing laws. -/

@[expose] public section
open Aeneas.Bounded authz
open AuthzProof.GatewaySchemaFull
open AuthzProof.GatewaySchemaTotal
open AuthzProof.GatewaySchemaComplete
open AuthzProof.GatewaySchemaParseFull
open AuthzProof.GatewaySchemaParseExact
open AuthzProof.GatewaySchemaParseFinal
open AuthzProof.GatewayTemplateExact
namespace AuthzProof.GatewayTemplateProof

private theorem slice_eq_of_val_eq {α : Type} {a b : Slice α}
    (h : a.val = b.val) : a = b := by
  cases a with | mk av ah =>
  cases b with | mk bv bh =>
  simp only [Slice.mk.injEq]
  exact h

private def ListFirstAt (xs : List Std.U8) (idx : Nat) : Prop :=
  idx ≤ xs.length ∧
    (∀ h : idx < xs.length, (xs[idx]'h).val = 61) ∧
    ∀ k (hk : k < xs.length), k < idx → (xs[k]'hk).val ≠ 61

private theorem firstEqIndex_eq_of_listFirstAt {xs : List Std.U8} {idx : Nat}
    (h : ListFirstAt xs idx) : firstEqIndex xs = idx := by
  induction xs generalizing idx with
  | nil =>
    rcases h with ⟨hle, _, _⟩
    have : idx = 0 := by simp at hle; omega
    subst this
    rfl
  | cons b bs ih =>
    rcases h with ⟨hle, hval, hno⟩
    cases idx with
    | zero =>
      have hb : b.val = 61 := by
        have := hval (Nat.succ_pos _)
        simpa using this
      simp [firstEqIndex, hb]
    | succ k =>
      have hbne : b.val ≠ 61 := by
        have := hno 0 (Nat.succ_pos _) (Nat.succ_pos _)
        simpa using this
      have hkLe : k ≤ bs.length := by simpa using hle
      have hkVal : ∀ h : k < bs.length, (bs[k]'h).val = 61 := by
        intro hk
        have h := hval (Nat.succ_lt_succ hk)
        simpa using h
      have hkNo : ∀ j (hj : j < bs.length), j < k → (bs[j]'hj).val ≠ 61 := by
        intro j hj hjk
        have h := hno (Nat.succ j) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hjk)
        simpa using h
      have hkFirst : firstEqIndex bs = k := ih ⟨hkLe, hkVal, hkNo⟩
      simp only [firstEqIndex, hbne, ite_false]
      rw [hkFirst]
      omega

private theorem firstAt_to_listFirstAt (slice : Slice Std.U8) (idx : Std.Usize)
    (h : FindByteExact.FirstAt slice (⟨61, by decide⟩ : Std.U8) idx) :
    ListFirstAt slice.val idx.val := by
  refine ⟨h.1, ?_, ?_⟩
  · intro hlt
    have hv := h.2.1 hlt
    have hget : (FindByteExact.getByte slice idx.val hlt).val =
        (slice.val[idx.val]'hlt).val := rfl
    rw [← hget]
    exact hv
  · intro k hk hkidx
    have hv := h.2.2 k hk hkidx
    have hget : (FindByteExact.getByte slice k hk).val =
        (slice.val[k]'hk).val := rfl
    rw [← hget]
    exact hv

theorem firstEqIndex_eq_of_firstAt (slice : Slice Std.U8) (idx : Std.Usize)
    (h : FindByteExact.FirstAt slice (⟨61, by decide⟩ : Std.U8) idx) :
    firstEqIndex slice.val = idx.val :=
  firstEqIndex_eq_of_listFirstAt (firstAt_to_listFirstAt slice idx h)


theorem firstEqSplit_of_find_byte (inside : Slice Std.U8) (eq : Std.Usize)
    (left right : Slice Std.U8)
    (hfind : request.find_byte inside (⟨61, by decide⟩ : Std.U8) = .ok eq)
    (hsplit : core.slice.Slice.split_at inside eq = .ok (left, right)) :
    FirstEqSplit inside.val left.val right.val ∧
      eq.val = firstEqIndex inside.val := by
  obtain ⟨idx, hparse, hfirst, huniq⟩ :=
    FindByteExact.find_byte_eq_expected inside (⟨61, by decide⟩ : Std.U8)
  have heq : eq = idx := Result.ok.inj (hfind.symm.trans hparse)
  have hfirstEq : FirstEqSplit inside.val left.val right.val := by
    have hfirst' : FindByteExact.FirstAt inside (⟨61, by decide⟩ : Std.U8) eq := by
      rw [heq]
      exact hfirst
    obtain ⟨l, r, hsl, hl, hr⟩ :=
      DottedPathFull.split_at_val_exact inside eq hfirst'.1
    have hpair : (left, right) = (l, r) := Result.ok.inj (hsplit.symm.trans hsl)
    have hleft : left.val = inside.val.take eq.val := by
      have := congrArg Prod.fst hpair
      subst this
      exact hl
    have hright : right.val = inside.val.drop eq.val := by
      have := congrArg Prod.snd hpair
      subst this
      exact hr
    have hidx : eq.val = firstEqIndex inside.val := by
      rw [heq]
      exact (firstEqIndex_eq_of_firstAt inside idx hfirst).symm
    refine ⟨?_, ?_⟩
    · rw [hleft, hidx]
    · rw [hright, hidx]
  exact ⟨hfirstEq, by
    rw [heq]
    exact (firstEqIndex_eq_of_firstAt inside idx hfirst).symm⟩

end AuthzProof.GatewayTemplateProof
