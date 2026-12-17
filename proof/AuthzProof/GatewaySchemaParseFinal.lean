module
public import AuthzProof.GatewaySchemaParseFull
public import AuthzProof.GatewaySchemaRoute

/-! Exact helper outcomes supporting the full gateway parse specification. -/

@[expose] public section
open Aeneas.Bounded authz
open AuthzProof.GatewaySchemaFull
open AuthzProof.GatewaySchemaTotal
open AuthzProof.GatewaySchemaComplete
open AuthzProof.GatewaySchemaParseFull
open AuthzProof.GatewaySchemaParseExact
namespace AuthzProof.GatewaySchemaParseFinal

namespace FindByteExact

private theorem uscalar_eq_iff' (a b : Std.U8) : (a = b) ↔ a.val = b.val :=
  AuthzProof.Primitives.uscalar_eq_iff a b

def getByte (slice : Slice Std.U8) (idx : Nat) (h : idx < slice.val.length) : Std.U8 :=
  slice.val[idx]

private theorem loop_runs (slice : Slice Std.U8) (target : Std.U8) (remaining : Nat) :
    ∀ (i : Std.Usize), i.val ≤ slice.val.length →
      slice.val.length - i.val = remaining →
      ∃ steps idx, steps ≤ slice.val.length - i.val + 1 ∧
        Runs (fun k => request.find_byte_loop.body slice target k) i steps (.ok idx) ∧
        i.val ≤ idx.val ∧ idx.val ≤ slice.val.length ∧
        (∀ (h : idx.val < slice.val.length),
          (getByte slice idx.val h).val = target.val) ∧
        (∀ k (hk : k < slice.val.length), i.val ≤ k → k < idx.val →
          (getByte slice k hk).val ≠ target.val) := by
  induction remaining using Nat.strongRecOn with
  | ind remaining ih =>
    intro i hi hrem
    by_cases hlt : i.val < slice.val.length
    · have hlt' : i < Slice.len slice := hlt
      have hidx : Slice.index_usize slice i = .ok slice.val[i.val] :=
        Slice.index_usize_of_lt slice i hlt
      by_cases hsame : slice.val[i.val].val = target.val
      · refine ⟨1, i, by omega, ?_, by omega, by omega, ?_, ?_⟩
        · apply Runs.done
          unfold request.find_byte_loop.body
          dsimp only
          rw [ite_eq_left hlt']
          simp only [hidx, bind_ok]
          have heq : slice.val[i.val] = target := UScalar.val_inj hsame
          simp only [heq, ite_true]
        · intro h
          exact hsame
        · intro k hk hik hki
          omega
      · have hnextSafe : i.val + 1 < UScalarTy.Usize.size := by
          have := slice.bound; omega
        let next : Std.Usize := ⟨i.val + 1, hnextSafe⟩
        have hnextVal : next.val = i.val + 1 := rfl
        have hadd : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok next :=
          UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) hnextSafe
        have hrem' : slice.val.length - next.val < remaining := by
          rw [← hrem]; dsimp [next]; omega
        obtain ⟨steps, idx, hbound, run, hiIdx, hidxLe, hfound, hnoBefore⟩ :=
          ih _ hrem' next (by dsimp [next]; omega) rfl
        refine ⟨steps + 1, idx, ?_, ?_, by omega, hidxLe, hfound, ?_⟩
        · dsimp [next] at hbound; omega
        · apply Runs.cont (x' := next)
          · unfold request.find_byte_loop.body
            dsimp only
            rw [ite_eq_left hlt']
            simp only [hidx, bind_ok]
            have hne : slice.val[i.val] ≠ target := by
              intro h; exact hsame (congrArg UScalar.val h)
            simp only [hne, ite_false, hadd]
            rfl
          · exact run
        · intro k hk hik hkidx
          by_cases hki : k = i.val
          · subst hki
            change slice.val[i.val].val ≠ target.val
            exact hsame
          · apply hnoBefore k hk
            · omega
            · exact hkidx
    · have hkEq : i.val = slice.val.length := Nat.le_antisymm hi (Nat.le_of_not_gt hlt)
      have hnot : ¬ (i < Slice.len slice) := hlt
      refine ⟨1, slice.len, by simp, ?_, by simp [Slice.len, hkEq],
        by simp [Slice.len], ?_, ?_⟩
      · apply Runs.done
        unfold request.find_byte_loop.body
        dsimp only
        rw [ite_eq_right hnot]
      · intro h
        simp [Slice.len] at h
      · intro k hk hk1 hk2
        have hklt : k < slice.val.length := by simpa [Slice.len] using hk2
        omega

def FirstAt (slice : Slice Std.U8) (target : Std.U8) (idx : Std.Usize) : Prop :=
  idx.val ≤ slice.val.length ∧
    (∀ (h : idx.val < slice.val.length),
      (getByte slice idx.val h).val = target.val) ∧
    ∀ k (hk : k < slice.val.length), k < idx.val →
      (getByte slice k hk).val ≠ target.val

theorem find_byte_eq_expected (slice : Slice Std.U8) (target : Std.U8) :
    ∃ idx, request.find_byte slice target = .ok idx ∧ FirstAt slice target idx ∧
      ∀ other, FirstAt slice target other → other = idx := by
  obtain ⟨steps, idx, hbound, run, _, hidxLe, hfound, hnoBefore⟩ :=
    loop_runs slice target slice.val.length (⟨0, by decide⟩) (Nat.zero_le _) (by simp)
  have hb : steps ≤ UScalarTy.Usize.size - (⟨0, by decide⟩ : Std.Usize).val := by
    have h := slice.bound; dsimp at hbound ⊢; omega
  have hloop : request.find_byte slice target = .ok idx := by
    unfold request.find_byte
    exact run.iterate_eq hb
  have hfirst : FirstAt slice target idx := by
    refine ⟨hidxLe, hfound, ?_⟩
    intro k hk hkidx
    exact hnoBefore k hk (Nat.zero_le _) hkidx
  refine ⟨idx, hloop, hfirst, ?_⟩
  intro other hother
  have hidxLe : idx.val ≤ slice.val.length := hfirst.1
  have hotherLe : other.val ≤ slice.val.length := hother.1
  by_cases hlt : other.val < idx.val
  · have hk : other.val < slice.val.length := by omega
    have hfoundOther := hother.2.1 hk
    have hno := hfirst.2.2 other.val hk hlt
    exact absurd hfoundOther hno
  · by_cases hgt : idx.val < other.val
    · have hk : idx.val < slice.val.length := by omega
      have hfoundIdx := hfirst.2.1 hk
      have hno := hother.2.2 idx.val hk hgt
      exact absurd hfoundIdx hno
    · apply UScalar.val_inj
      omega

end FindByteExact

namespace SnakeOutcome

noncomputable def snakeExpected (bytes : Slice Std.U8) : name.Text := by
  classical
  exact if h : ∃ text, SnakeFull.SnakeResultSpec bytes text then
    Classical.choose h
  else (Str.ofBytes []).bytes

theorem snake_eq_expected (bytes : Slice Std.U8)
    (hcap : 2 * bytes.val.length < UScalarTy.Usize.size) :
    request.snake bytes = .ok (snakeExpected bytes) := by
  obtain ⟨text, hparse, hspec⟩ := SnakeFull.snake_total_and_exact bytes hcap
  have hex : ∃ text, SnakeFull.SnakeResultSpec bytes text := ⟨text, hspec⟩
  have hchoose : SnakeFull.SnakeResultSpec bytes (Classical.choose hex) :=
    Classical.choose_spec hex
  have heq : snakeExpected bytes = text := by
    unfold snakeExpected
    rw [dite_eq_left hex]
    exact SemanticOutcomes.snake_spec_unique hchoose hspec
  rw [hparse, heq]

end SnakeOutcome

end AuthzProof.GatewaySchemaParseFinal
