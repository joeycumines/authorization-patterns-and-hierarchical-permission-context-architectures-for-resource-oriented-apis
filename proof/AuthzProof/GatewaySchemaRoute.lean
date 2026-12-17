module
public import AuthzProof.GatewaySchemaComplete

/-! Further exactness results for gateway parsing, routing, normalization and schema
    decoding. All definitions are the unedited generated ones. -/

@[expose] public section
open Aeneas.Bounded authz
open AuthzProof.GatewaySchemaFull
open AuthzProof.GatewaySchemaTotal
namespace AuthzProof.GatewaySchemaRoute

-- ---------------------------------------------------------------------------
-- Exact `match_raw_body` result.

namespace RawBodyExact

def NoColon (xs : List Std.U8) : Prop :=
  ∀ b ∈ xs, b.val ≠ 58

def NoColonSlice (raw : Slice Std.U8) (i : Std.Usize) : Prop :=
  NoColon (raw.val.drop i.val)

private theorem loop_no_colon (raw : Slice Std.U8) (suffix : Std.Usize)
    (hsuffix : suffix = Slice.len raw) (remaining : Nat) :
    ∀ (i : Std.Usize), i.val ≤ raw.val.length →
      raw.val.length - i.val = remaining →
      NoColonSlice raw i →
      ∃ steps, steps ≤ raw.val.length - i.val + 1 ∧
        Runs (fun j => request.match_raw_body_loop.body raw suffix j)
          i steps (.ok (Slice.len raw)) := by
  induction remaining using Nat.strongRecOn with
  | ind remaining ih =>
    intro i hi hrem hnc
    by_cases hlt : i.val < raw.val.length
    · have hlt' : i < Slice.len raw := hlt
      have hidx : Slice.index_usize raw i = .ok raw.val[i.val] :=
        Slice.index_usize_of_lt raw i hlt
      have hnotcolon : raw.val[i.val].val ≠ 58 := by
        apply hnc raw.val[i.val]
        rw [List.drop_eq_getElem_cons (l := raw.val) (i := i.val) (h := hlt)]
        exact List.mem_cons_self
      have hnextSafe : i.val + 1 < UScalarTy.Usize.size := by
        have := raw.bound; omega
      let next : Std.Usize := ⟨i.val + 1, hnextSafe⟩
      have hnextVal : next.val = i.val + 1 := rfl
      have hadd : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok next :=
        UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) hnextSafe
      have hncNext : NoColonSlice raw next := by
        intro b hb
        apply hnc b
        have hd := List.drop_eq_getElem_cons (l := raw.val) (i := i.val) (h := hlt)
        have hdrop : raw.val.drop i.val =
            raw.val[i.val] :: raw.val.drop next.val := by
          have hnextVal : next.val = i.val + 1 := rfl
          rw [hnextVal]
          exact hd
        rw [hdrop]
        exact List.mem_cons_of_mem _ hb
      have hrem' : raw.val.length - next.val < remaining := by
        rw [← hrem]; dsimp [next]; omega
      obtain ⟨steps, bound, run⟩ :=
        ih _ hrem' next (by dsimp [next]; omega) rfl hncNext
      refine ⟨steps + 1, ?_, ?_⟩
      · dsimp [next] at bound; omega
      · apply Runs.cont (x' := next)
        · unfold request.match_raw_body_loop.body
          dsimp only
          rw [ite_eq_left hlt']
          simp only [hidx, bind_ok]
          have hne : raw.val[i.val] ≠ (⟨58, by decide⟩ : Std.U8) := by
            intro h; exact hnotcolon (congrArg UScalar.val h)
          simp only [hne, ite_false, hadd]
          rfl
        · exact run
    · have hkEq : i.val = raw.val.length := Nat.le_antisymm hi (Nat.le_of_not_gt hlt)
      have hnot : ¬ (i < Slice.len raw) := hlt
      refine ⟨1, by omega, ?_⟩
      apply Runs.done
      unfold request.match_raw_body_loop.body
      dsimp only
      rw [ite_eq_right hnot]
      rw [hsuffix]

private theorem loop_has_colon (raw : Slice Std.U8) (suffix : Std.Usize)
    (remaining : Nat) :
    ∀ (i : Std.Usize), i.val ≤ raw.val.length →
      raw.val.length - i.val = remaining →
      (∃ b ∈ raw.val.drop i.val, b.val = 58) →
      ∃ steps out, out.val < raw.val.length ∧
        steps ≤ raw.val.length - i.val + 1 ∧
        Runs (fun j => request.match_raw_body_loop.body raw suffix j)
          i steps (.ok out) := by
  induction remaining using Nat.strongRecOn with
  | ind remaining ih =>
    intro i hi hrem hcol
    by_cases hlt : i.val < raw.val.length
    · have hlt' : i < Slice.len raw := hlt
      have hidx : Slice.index_usize raw i = .ok raw.val[i.val] :=
        Slice.index_usize_of_lt raw i hlt
      by_cases hcolon : raw.val[i.val].val = 58
      · refine ⟨1, i, hlt, by omega, ?_⟩
        apply Runs.done
        unfold request.match_raw_body_loop.body
        dsimp only
        rw [ite_eq_left hlt']
        simp only [hidx, bind_ok]
        have heq : raw.val[i.val] = (⟨58, by decide⟩ : Std.U8) :=
          UScalar.val_inj hcolon
        simp only [heq, ite_true]
      · obtain ⟨b, hb, hbval⟩ := hcol
        have hdrop : raw.val.drop i.val =
            raw.val[i.val] :: raw.val.drop (i.val + 1) :=
          List.drop_eq_getElem_cons (l := raw.val) (i := i.val) (h := hlt)
        have hbTail : b ∈ raw.val.drop (i.val + 1) := by
          rw [hdrop] at hb
          rcases List.mem_cons.mp hb with hEq | hmem
          · rw [hEq] at hbval
            exact absurd hbval hcolon
          · exact hmem
        have hnextSafe : i.val + 1 < UScalarTy.Usize.size := by
          have := raw.bound; omega
        let next : Std.Usize := ⟨i.val + 1, hnextSafe⟩
        have hnextVal : next.val = i.val + 1 := rfl
        have hadd : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok next :=
          UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) hnextSafe
        have hbTail' : b ∈ raw.val.drop next.val := by
          simpa only [next] using hbTail
        have hrem' : raw.val.length - next.val < remaining := by
          rw [← hrem]; dsimp [next]; omega
        obtain ⟨steps, out, houtLt, bound, run⟩ :=
          ih _ hrem' next (by dsimp [next]; omega) rfl ⟨b, hbTail', hbval⟩
        refine ⟨steps + 1, out, houtLt, ?_, ?_⟩
        · dsimp [next] at bound; omega
        · apply Runs.cont (x' := next)
          · unfold request.match_raw_body_loop.body
            dsimp only
            rw [ite_eq_left hlt']
            simp only [hidx, bind_ok]
            have hne : raw.val[i.val] ≠ (⟨58, by decide⟩ : Std.U8) := by
              intro h; exact hcolon (congrArg UScalar.val h)
            simp only [hne, ite_false, hadd]
            rfl
          · exact run
    · have hkEq : i.val = raw.val.length := Nat.le_antisymm hi (Nat.le_of_not_gt hlt)
      obtain ⟨b, hb, _⟩ := hcol
      have hnil : raw.val.drop i.val = [] := by
        rw [hkEq, List.drop_length]
      rw [hnil] at hb
      simp at hb

def Spec (template : name.Text) (o : Option (Option name.Text)) : Prop :=
  (NoColon template.val ∧
      ∃ star : name.Text, o = some (some star) ∧ star.val.map UScalar.val = [42]) ∨
    ((∃ b ∈ template.val, b.val = 58) ∧ o = some none)

theorem match_raw_body_total_and_exact (template : name.Text) :
    ∃ o, request.match_raw_body template = .ok o ∧ Spec template o := by
  have hraw : name.Text.as_bytes template = .ok template := rfl
  unfold request.match_raw_body
  simp only [hraw, bind_ok]
  by_cases hcolon : ∃ b ∈ template.val, b.val = 58
  · obtain ⟨steps, out, houtLt, bound, run⟩ :=
      loop_has_colon template (Slice.len template) template.val.length
        (⟨0, by decide⟩) (Nat.zero_le _) (by simp)
        (by rcases hcolon with ⟨b, hb, hv⟩; exact ⟨b, by simpa using hb, hv⟩)
    have hb : steps ≤ UScalarTy.Usize.size - (⟨0, by decide⟩ : Std.Usize).val := by
      dsimp at bound ⊢
      have := template.bound
      omega
    have hloop : request.match_raw_body_loop template (Slice.len template)
        (⟨0, by decide⟩) = .ok out := run.iterate_eq hb
    simp only [hloop, bind_ok]
    have hne : out ≠ Slice.len template := by
      intro heq
      have hv := congrArg UScalar.val heq
      have houtVal : out.val < template.val.length := houtLt
      change out.val = template.val.length at hv
      omega
    have hnot : ¬ out = Slice.len template := hne
    simp only [hnot, ite_false]
    refine ⟨some none, ?_, ?_⟩
    · by_cases hgt : out > (⟨0, by decide⟩ : Std.Usize)
      · simp [hgt]
      · simp [hgt]
    · right
      exact ⟨hcolon, rfl⟩
  · have hnc : NoColon template.val := by
      intro b hb hv
      exact hcolon ⟨b, hb, hv⟩
    obtain ⟨steps, bound, run⟩ :=
      loop_no_colon template (Slice.len template) rfl template.val.length
        (⟨0, by decide⟩) (Nat.zero_le _) (by simp)
        (by intro b hb; apply hnc b; simpa using hb)
    have hb : steps ≤ UScalarTy.Usize.size - (⟨0, by decide⟩ : Std.Usize).val := by
      dsimp at bound ⊢
      have := template.bound
      omega
    have hloop : request.match_raw_body_loop template (Slice.len template)
        (⟨0, by decide⟩) = .ok (Slice.len template) := run.iterate_eq hb
    simp only [hloop, bind_ok, ite_true]
    let star : name.Text := (Str.ofBytes [42]).bytes
    have hstar : name.Text.Insts.CoreConvertFromShared0Str.from
        (Str.ofBytes [42]) = Result.ok star :=
      AuthzProof.textFrom (Str.ofBytes [42])
    simp only [hstar, bind_ok]
    refine ⟨some (some star), rfl, ?_⟩
    left
    refine ⟨hnc, star, rfl, ?_⟩
    rfl

end RawBodyExact

end AuthzProof.GatewaySchemaRoute
