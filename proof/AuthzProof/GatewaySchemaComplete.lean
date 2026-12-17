module
public import AuthzProof.GatewaySchemaFull
public import AuthzProof.GatewaySchemaTotal

/-! Further complete laws for gateway lexical helpers and schema decoding. -/

@[expose] public section
open Aeneas.Bounded authz
open AuthzProof.GatewaySchemaFull
open AuthzProof.GatewaySchemaTotal
namespace AuthzProof.GatewaySchemaComplete

-- ---------------------------------------------------------------------------
-- literal_part: total and exact predicate.

namespace LiteralPart

def StructuralByte (b : Std.U8) : Prop :=
  b.val = 123 ∨ b.val = 125 ∨ b.val = 63 ∨ b.val = 35

instance (b : Std.U8) : Decidable (StructuralByte b) := by
  unfold StructuralByte
  infer_instance

def Clean (part : Slice Std.U8) (i : Std.Usize) : Prop :=
  ∀ b ∈ part.val.drop i.val, ¬ StructuralByte b

def Accepted (part : Slice Std.U8) : Prop :=
  part.val ≠ [] ∧ Clean part ⟨0, by decide⟩

private theorem byte_flag_decide (b : Std.U8) :
    (match b with
      | (UScalar.mk (123) _) => Result.ok true
      | (UScalar.mk (125) _) => Result.ok true
      | (UScalar.mk (63) _) => Result.ok true
      | (UScalar.mk (35) _) => Result.ok true
      | _ => Result.ok false) = Result.ok (decide (StructuralByte b)) := by
  rcases b with ⟨n, hn⟩
  by_cases h1 : n = 123 <;> by_cases h2 : n = 125 <;>
    by_cases h3 : n = 63 <;> by_cases h4 : n = 35 <;>
    simp [h1, h2, h3, h4, StructuralByte]

private theorem clean_cons_iff (part : Slice Std.U8) (i next : Std.Usize)
    (hlt : i.val < part.val.length)
    (hnext : next.val = i.val + 1)
    (hnonstruct : ¬ StructuralByte part.val[i.val]) : Clean part i ↔ Clean part next := by
  have hdrop : part.val.drop i.val =
      part.val[i.val] :: part.val.drop next.val := by
    have hd := List.drop_eq_getElem_cons (l := part.val) (i := i.val) (h := hlt)
    rw [hnext]
    exact hd
  constructor
  · intro h b hb
    apply h b
    rw [hdrop]
    exact List.mem_cons_of_mem _ hb
  · intro h b hb
    rw [hdrop] at hb
    rcases List.mem_cons.mp hb with rfl | htail
    · exact hnonstruct
    · exact h b htail

private theorem loop_runs (part : Slice Std.U8) (remaining : Nat) :
    ∀ (i : Std.Usize), i.val ≤ part.val.length →
      part.val.length - i.val = remaining →
      ∃ steps flag, steps ≤ part.val.length - i.val + 1 ∧
        Runs (fun j => request.literal_part_loop.body part j) i steps (.ok flag) ∧
        (flag = true ↔ Clean part i) := by
  induction remaining using Nat.strongRecOn with
  | ind remaining ih =>
    intro i hi hrem
    by_cases hlt : i.val < part.val.length
    · have hlt' : i < Slice.len part := hlt
      have hidx : Slice.index_usize part i = .ok part.val[i.val] :=
        Slice.index_usize_of_lt part i hlt
      have hflagExpr := byte_flag_decide part.val[i.val]
      have hnextSafe : i.val + 1 < UScalarTy.Usize.size := by
        have := part.bound; omega
      let next : Std.Usize := ⟨i.val + 1, hnextSafe⟩
      have hnextVal : next.val = i.val + 1 := rfl
      have hadd : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok next :=
        UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) hnextSafe
      by_cases structural : StructuralByte part.val[i.val]
      · refine ⟨1, false, by omega, ?_, ?_⟩
        · apply Runs.done
          unfold request.literal_part_loop.body
          rw [ite_eq_left hlt']
          simp only [hidx, bind_ok]
          split <;> simp_all [StructuralByte]
        · constructor
          · intro h; cases h
          · intro hclean
            have hd := List.drop_eq_getElem_cons (l := part.val) (i := i.val) (h := hlt)
            have hmem : part.val[i.val] ∈ part.val.drop i.val := by
              rw [hd]
              exact List.mem_cons_self
            exact (hclean _ hmem structural).elim
      · have hrem' : part.val.length - next.val < remaining := by
          rw [← hrem]; dsimp [next]; omega
        obtain ⟨steps, outFlag, bound, run, spec⟩ :=
          ih _ hrem' next (by dsimp [next]; omega) rfl
        have hcleanIff := clean_cons_iff part i next hlt hnextVal structural
        refine ⟨steps + 1, outFlag, ?_, ?_, ?_⟩
        · dsimp [next] at bound; omega
        · apply Runs.cont (x' := next)
          · unfold request.literal_part_loop.body
            dsimp only
            rw [ite_eq_left hlt']
            simp only [hidx, bind_ok]
            split <;> simp_all [StructuralByte]
          · exact run
        · rw [spec, hcleanIff]
    · have hkEq : i.val = part.val.length := Nat.le_antisymm hi (Nat.le_of_not_gt hlt)
      have hnot : ¬ (i < Slice.len part) := hlt
      refine ⟨1, true, by omega, ?_, ?_⟩
      · apply Runs.done
        unfold request.literal_part_loop.body
        dsimp only
        rw [ite_eq_right hnot]
      · constructor
        · intro _
          intro b hb
          have hnil : part.val.drop i.val = [] := by
            rw [hkEq, List.drop_length]
          rw [hnil] at hb
          simp at hb
        · intro _; rfl

theorem literal_part_total_and_exact (part : Slice Std.U8) :
    ∃ flag, request.literal_part part = .ok flag ∧
      (flag = true ↔ Accepted part) := by
  obtain ⟨emptyFlag, hempty⟩ : ∃ b, core.slice.Slice.is_empty part = .ok b :=
    ⟨decide (part.val = []), AuthzProof.Primitives.slice_is_empty_exact part⟩
  unfold request.literal_part
  simp only [hempty, bind_ok]
  cases emptyFlag with
  | true =>
    have hdec : decide (part.val = []) = true := by
      have h := hempty
      rw [AuthzProof.Primitives.slice_is_empty_exact] at h
      exact Result.ok.inj h
    have hemptyVal : part.val = [] := of_decide_eq_true hdec
    refine ⟨false, ?_, ?_⟩
    · simp
    · constructor
      · intro h; cases h
      · intro hacc
        exact (hacc.1 hemptyVal).elim
  | false =>
    have hdec : decide (part.val = []) = false := by
      have h := hempty
      rw [AuthzProof.Primitives.slice_is_empty_exact] at h
      exact Result.ok.inj h
    have hnotEmpty : part.val ≠ [] := by
      intro h; rw [h] at hdec; simp at hdec
    obtain ⟨steps, flag, bound, run, spec⟩ :=
      loop_runs part part.val.length (⟨0, by decide⟩) (Nat.zero_le _) (by simp)
    have hbound : steps ≤ UScalarTy.Usize.size - (⟨0, by decide⟩ : Std.Usize).val := by
      dsimp at bound ⊢
      have := part.bound
      omega
    refine ⟨flag, ?_, ?_⟩
    · simp only [Bool.false_eq_true, ite_false]
      exact run.iterate_eq hbound
    · rw [spec]
      unfold Accepted
      constructor
      · intro hclean
        exact ⟨hnotEmpty, by simpa using hclean⟩
      · intro h
        simpa using h.2

end LiteralPart


-- ---------------------------------------------------------------------------
-- camel_suffix: total and exact predicate.

namespace CamelSuffix

def AlphaNumByte (b : Std.U8) : Prop :=
  (97 ≤ b.val ∧ b.val ≤ 122) ∨ (65 ≤ b.val ∧ b.val ≤ 90) ∨
    (48 ≤ b.val ∧ b.val ≤ 57)

def AlphaLetterByte (b : Std.U8) : Prop :=
  (97 ≤ b.val ∧ b.val ≤ 122) ∨ (65 ≤ b.val ∧ b.val ≤ 90)

instance (b : Std.U8) : Decidable (AlphaNumByte b) := by
  unfold AlphaNumByte; infer_instance

instance (b : Std.U8) : Decidable (AlphaLetterByte b) := by
  unfold AlphaLetterByte; infer_instance

def alnumExpr (b : Std.U8) : Result Bool :=
  if (⟨97, by decide⟩ : Std.U8) <= b
  then
    if b <= (⟨122, by decide⟩ : Std.U8)
    then Result.ok true
    else
      if (⟨65, by decide⟩ : Std.U8) <= b
      then
        if b <= (⟨90, by decide⟩ : Std.U8)
        then Result.ok true
        else if (⟨48, by decide⟩ : Std.U8) <= b
             then if b <= (⟨57, by decide⟩ : Std.U8)
                  then Result.ok true
                  else Result.ok false
             else Result.ok false
      else if (⟨48, by decide⟩ : Std.U8) <= b
           then if b <= (⟨57, by decide⟩ : Std.U8)
                then Result.ok true
                else Result.ok false
           else Result.ok false
  else
    if (⟨65, by decide⟩ : Std.U8) <= b
    then
      if b <= (⟨90, by decide⟩ : Std.U8)
      then Result.ok true
      else if (⟨48, by decide⟩ : Std.U8) <= b
           then if b <= (⟨57, by decide⟩ : Std.U8)
                then Result.ok true
                else Result.ok false
           else Result.ok false
    else if (⟨48, by decide⟩ : Std.U8) <= b
         then if b <= (⟨57, by decide⟩ : Std.U8)
              then Result.ok true
              else Result.ok false
         else Result.ok false

theorem alnumExpr_ok (b : Std.U8) :
    alnumExpr b = .ok (decide (AlphaNumByte b)) := by
  rcases b with ⟨n, hn⟩
  by_cases h1 : 97 ≤ n <;> by_cases h2 : n ≤ 122 <;> by_cases h3 : 65 ≤ n <;>
    by_cases h4 : n ≤ 90 <;> by_cases h5 : 48 ≤ n <;> by_cases h6 : n ≤ 57 <;>
    simp [alnumExpr, AlphaNumByte, AuthzProof.Primitives.uscalar_le_iff,
      h1, h2, h3, h4, h5, h6]

def clean (bytes : Slice Std.U8) (i : Std.Usize) : Prop :=
  ∀ b ∈ bytes.val.drop i.val, AlphaNumByte b

def Accepted (bytes : Slice Std.U8) : Prop :=
  bytes.val = [] ∨
    (∃ first rest, bytes.val = first :: rest ∧ AlphaLetterByte first ∧
      ∀ b ∈ rest, AlphaNumByte b)

private theorem drop_cons (bytes : Slice Std.U8) (i : Std.Usize)
    (hlt : i.val < bytes.val.length) (next : Std.Usize) (hnext : next.val = i.val + 1) :
    bytes.val.drop i.val = bytes.val[i.val] :: bytes.val.drop next.val := by
  have hd := List.drop_eq_getElem_cons (l := bytes.val) (i := i.val) (h := hlt)
  rw [hnext]
  exact hd

private theorem loop_runs (bytes : Slice Std.U8) (remaining : Nat) :
    ∀ (i : Std.Usize), i.val ≤ bytes.val.length →
      bytes.val.length - i.val = remaining →
      ∃ steps flag, steps ≤ bytes.val.length - i.val + 1 ∧
        Runs (fun j => request.camel_suffix_loop.body bytes j) i steps (.ok flag) ∧
        (flag = true ↔ clean bytes i) := by
  induction remaining using Nat.strongRecOn with
  | ind remaining ih =>
    intro i hi hrem
    by_cases hlt : i.val < bytes.val.length
    · have hlt' : i < Slice.len bytes := hlt
      have hidx : Slice.index_usize bytes i = .ok bytes.val[i.val] :=
        Slice.index_usize_of_lt bytes i hlt
      have hnextSafe : i.val + 1 < UScalarTy.Usize.size := by
        have := bytes.bound; omega
      let next : Std.Usize := ⟨i.val + 1, hnextSafe⟩
      have hnextVal : next.val = i.val + 1 := rfl
      have hadd : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok next :=
        UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) hnextSafe
      by_cases alnum : AlphaNumByte bytes.val[i.val]
      · have hdecTrue : decide (AlphaNumByte bytes.val[i.val]) = true :=
          decide_eq_true alnum
        have hrem' : bytes.val.length - next.val < remaining := by
          rw [← hrem]; dsimp [next]; omega
        obtain ⟨steps, outFlag, bound, run, spec⟩ :=
          ih _ hrem' next (by dsimp [next]; omega) rfl
        have hcleanIff' : clean bytes i ↔ clean bytes next := by
          have hdrop := drop_cons bytes i hlt next hnextVal
          constructor
          · intro h b hb
            apply h b
            rw [hdrop]
            exact List.mem_cons_of_mem _ hb
          · intro h b hb
            rw [hdrop] at hb
            rcases List.mem_cons.mp hb with rfl | htail
            · exact alnum
            · exact h b htail
        refine ⟨steps + 1, outFlag, ?_, ?_, ?_⟩
        · dsimp [next] at bound; omega
        · apply Runs.cont (x' := next)
          · unfold request.camel_suffix_loop.body
            dsimp only
            rw [ite_eq_left hlt']
            simp only [hidx, bind_ok]
            unfold AlphaNumByte at alnum
            rcases alnum with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              simp [AuthzProof.Primitives.uscalar_le_iff, h1, h2, hadd]
          · exact run
        · rw [spec, hcleanIff']
      · have hdecFalse : decide (AlphaNumByte bytes.val[i.val]) = false :=
          decide_eq_false alnum
        refine ⟨1, false, by omega, ?_, ?_⟩
        · apply Runs.done
          unfold request.camel_suffix_loop.body
          rw [ite_eq_left hlt']
          simp only [hidx, bind_ok]
          by_cases h1 : 97 ≤ bytes.val[i.val].val <;>
            by_cases h2 : bytes.val[i.val].val ≤ 122 <;>
            by_cases h3 : 65 ≤ bytes.val[i.val].val <;>
            by_cases h4 : bytes.val[i.val].val ≤ 90 <;>
            by_cases h5 : 48 ≤ bytes.val[i.val].val <;>
            by_cases h6 : bytes.val[i.val].val ≤ 57 <;>
            simp [AuthzProof.Primitives.uscalar_le_iff, AlphaNumByte,
              h1, h2, h3, h4, h5, h6] at alnum ⊢
        · constructor
          · intro h; cases h
          · intro hclean
            have hdrop := drop_cons bytes i hlt next hnextVal
            have hmem : bytes.val[i.val] ∈ bytes.val.drop i.val := by
              rw [hdrop]
              exact List.mem_cons_self
            exact (alnum (hclean _ hmem)).elim
    · have hkEq : i.val = bytes.val.length := Nat.le_antisymm hi (Nat.le_of_not_gt hlt)
      have hnot : ¬ (i < Slice.len bytes) := hlt
      refine ⟨1, true, by omega, ?_, ?_⟩
      · apply Runs.done
        unfold request.camel_suffix_loop.body
        dsimp only
        rw [ite_eq_right hnot]
      · constructor
        · intro _
          intro b hb
          have hnil : bytes.val.drop i.val = [] := by
            rw [hkEq, List.drop_length]
          rw [hnil] at hb
          simp at hb
        · intro _; rfl

def letterExpr (b : Std.U8) : Result Bool :=
  if (⟨97, by decide⟩ : Std.U8) <= b
  then
    if b <= (⟨122, by decide⟩ : Std.U8) then Result.ok true
    else if (⟨65, by decide⟩ : Std.U8) <= b
         then if b <= (⟨90, by decide⟩ : Std.U8)
              then Result.ok true else Result.ok false
         else Result.ok false
  else
    if (⟨65, by decide⟩ : Std.U8) <= b
    then if b <= (⟨90, by decide⟩ : Std.U8)
         then Result.ok true else Result.ok false
    else Result.ok false

theorem letterExpr_ok (b : Std.U8) :
    letterExpr b = .ok (decide (AlphaLetterByte b)) := by
  rcases b with ⟨n, hn⟩
  by_cases h1 : 97 ≤ n <;> by_cases h2 : n ≤ 122 <;>
    by_cases h3 : 65 ≤ n <;> by_cases h4 : n ≤ 90 <;>
    simp [letterExpr, AlphaLetterByte, AuthzProof.Primitives.uscalar_le_iff,
      h1, h2, h3, h4]

theorem camel_suffix_total_and_exact (bytes : Slice Std.U8) :
    ∃ flag, request.camel_suffix bytes = .ok flag ∧
      (flag = true ↔ Accepted bytes) := by
  obtain ⟨emptyFlag, hempty⟩ : ∃ b, core.slice.Slice.is_empty bytes = .ok b :=
    ⟨decide (bytes.val = []), AuthzProof.Primitives.slice_is_empty_exact bytes⟩
  unfold request.camel_suffix
  simp only [hempty, bind_ok]
  cases emptyFlag with
  | true =>
    have hdec : decide (bytes.val = []) = true := by
      have h := hempty
      rw [AuthzProof.Primitives.slice_is_empty_exact] at h
      exact Result.ok.inj h
    have hemptyVal : bytes.val = [] := of_decide_eq_true hdec
    refine ⟨true, ?_, ?_⟩
    · simp
    · simp [Accepted, hemptyVal]
  | false =>
    have hdec : decide (bytes.val = []) = false := by
      have h := hempty
      rw [AuthzProof.Primitives.slice_is_empty_exact] at h
      exact Result.ok.inj h
    have hnonempty : bytes.val ≠ [] := by
      intro h; rw [h] at hdec; simp at hdec
    have hpos : 0 < bytes.val.length := List.length_pos_iff.mpr hnonempty
    have hidx0 : Slice.index_usize bytes ⟨0, by decide⟩ = .ok bytes.val[0] :=
      Slice.index_usize_of_lt bytes ⟨0, by decide⟩ hpos
    simp only [hidx0, bind_ok]
    by_cases hletter : AlphaLetterByte bytes.val[0]
    · have hdecTrue : decide (AlphaLetterByte bytes.val[0]) = true :=
        decide_eq_true hletter
      have hstartLe : (⟨1, by decide⟩ : Std.Usize).val ≤ bytes.val.length := hpos
      obtain ⟨steps, flag, bound, run, spec⟩ :=
        loop_runs bytes (bytes.val.length - 1) (⟨1, by decide⟩) hstartLe (by simp)
      have hbound : steps ≤ UScalarTy.Usize.size - (⟨1, by decide⟩ : Std.Usize).val := by
        dsimp at bound ⊢
        have := bytes.bound
        omega
      refine ⟨flag, ?_, ?_⟩
      · simp only [Bool.false_eq_true, ite_false]
        unfold AlphaLetterByte at hletter
        rcases hletter with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp only [AuthzProof.Primitives.uscalar_le_iff, h1, h2, ite_true]
          rw [← run.iterate_eq hbound]
          congr 1
        · have hnot : ¬ 97 ≤ bytes.val[0].val := by omega
          simp only [AuthzProof.Primitives.uscalar_le_iff, h1, h2, hnot, ite_true,
            ite_false]
          rw [← run.iterate_eq hbound]
          congr 1
      · rw [spec]
        unfold Accepted
        constructor
        · intro hclean
          right
          refine ⟨bytes.val[0], bytes.val.drop 1, ?_, hletter, ?_⟩
          · have hd := List.drop_eq_getElem_cons (l := bytes.val)
              (i := 0) (h := hpos)
            simpa using hd
          · intro b hb
            apply hclean b
            simpa using hb
        · intro hacc
          rcases hacc with hnil | ⟨first, rest, hcons, hletter', hrest⟩
          · exact absurd hnil hnonempty
          · intro b hb
            have hdrop1 : bytes.val.drop 1 = rest := by
              rw [hcons]; rfl
            rw [hdrop1] at hb
            exact hrest b hb
    · refine ⟨false, ?_, ?_⟩
      · simp only [Bool.false_eq_true, ite_false]
        by_cases h1 : 97 ≤ bytes.val[0].val <;>
          by_cases h2 : bytes.val[0].val ≤ 122 <;>
          by_cases h3 : 65 ≤ bytes.val[0].val <;>
          by_cases h4 : bytes.val[0].val ≤ 90 <;>
          simp [AuthzProof.Primitives.uscalar_le_iff, AlphaLetterByte,
            h1, h2, h3, h4] at hletter ⊢
      · constructor
        · intro h; cases h
        · intro hacc
          rcases hacc with hnil | ⟨first, rest, hcons, hletter', hrest⟩
          · exact (hnonempty hnil).elim
          · have hfirstEq : bytes.val[0] = first := by
              simp [hcons]
            rw [hfirstEq] at hletter
            exact (hletter hletter').elim

end CamelSuffix

-- ---------------------------------------------------------------------------
-- Lexical character predicates and `is_alnum_under`, `component`.

namespace Lexical

def Lower (b : Std.U8) : Prop := 97 ≤ b.val ∧ b.val ≤ 122
def Upper (b : Std.U8) : Prop := 65 ≤ b.val ∧ b.val ≤ 90
def Digit (b : Std.U8) : Prop := 48 ≤ b.val ∧ b.val ≤ 57
def AlnumUnder (b : Std.U8) (upper : Bool) : Prop :=
  Lower b ∨ Digit b ∨ b.val = 95 ∨ (upper = true ∧ Upper b)

instance (b : Std.U8) : Decidable (Lower b) := by unfold Lower; infer_instance
instance (b : Std.U8) : Decidable (Upper b) := by unfold Upper; infer_instance
instance (b : Std.U8) : Decidable (Digit b) := by unfold Digit; infer_instance
instance (b : Std.U8) (upper : Bool) : Decidable (AlnumUnder b upper) := by
  unfold AlnumUnder; infer_instance

theorem is_alnum_under_total_and_exact (byte : Std.U8) (upper : Bool) :
    ∃ b, request.is_alnum_under byte upper = .ok b ∧
      (b = true ↔ AlnumUnder byte upper) := by
  unfold request.is_alnum_under
  rcases upper with _ | _
  · rcases byte with ⟨n, hn⟩
    by_cases h1 : 97 ≤ n <;> by_cases h2 : n ≤ 122 <;>
      by_cases h3 : 48 ≤ n <;> by_cases h4 : n ≤ 57 <;>
      by_cases h5 : n = 95 <;>
      simp [AlnumUnder, Lower, Digit, Upper, AuthzProof.Primitives.uscalar_le_iff,
        AuthzProof.Primitives.uscalar_eq_iff, h1, h2, h3, h4, h5]
  · rcases byte with ⟨n, hn⟩
    by_cases h1 : 97 ≤ n <;> by_cases h2 : n ≤ 122 <;>
      by_cases h3 : 65 ≤ n <;> by_cases h4 : n ≤ 90 <;>
      by_cases h5 : 48 ≤ n <;> by_cases h6 : n ≤ 57 <;>
      by_cases h7 : n = 95 <;>
      simp [AlnumUnder, Lower, Digit, Upper, AuthzProof.Primitives.uscalar_le_iff,
        AuthzProof.Primitives.uscalar_eq_iff, h1, h2, h3, h4, h5, h6, h7]

def ComponentList (seg : List Std.U8) (upper : Bool) : Prop :=
  ∃ first rest, seg = first :: rest ∧ Lower first ∧
    ∀ b ∈ rest, AlnumUnder b upper

def Component (bytes : Slice Std.U8) (upper : Bool) : Prop :=
  ComponentList bytes.val upper

def Remain (bytes : Slice Std.U8) (upper : Bool) (i : Std.Usize) : Prop :=
  ∀ b ∈ bytes.val.drop i.val, AlnumUnder b upper

end Lexical

namespace ComponentFull

open Lexical

private theorem loop_runs (bytes : Slice Std.U8) (upper : Bool) (remaining : Nat) :
    ∀ (i : Std.Usize), i.val ≤ bytes.val.length →
      bytes.val.length - i.val = remaining →
      ∃ steps flag, steps ≤ bytes.val.length - i.val + 1 ∧
        Runs (fun j => request.component_loop.body bytes upper j) i steps (.ok flag) ∧
        (flag = true ↔ Remain bytes upper i) := by
  induction remaining using Nat.strongRecOn with
  | ind remaining ih =>
    intro i hi hrem
    by_cases hlt : i.val < bytes.val.length
    · have hlt' : i < Slice.len bytes := hlt
      have hidx : Slice.index_usize bytes i = .ok bytes.val[i.val] :=
        Slice.index_usize_of_lt bytes i hlt
      obtain ⟨flag, hflag, hspec⟩ := is_alnum_under_total_and_exact bytes.val[i.val] upper
      have hnextSafe : i.val + 1 < UScalarTy.Usize.size := by
        have := bytes.bound; omega
      let next : Std.Usize := ⟨i.val + 1, hnextSafe⟩
      have hadd : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok next :=
        UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) hnextSafe
      have hdrop : bytes.val.drop i.val =
          bytes.val[i.val] :: bytes.val.drop next.val := by
        exact List.drop_eq_getElem_cons (l := bytes.val) (i := i.val) (h := hlt)
      by_cases good : AlnumUnder bytes.val[i.val] upper
      · have hflagTrue : flag = true := hspec.mpr good
        have hrem' : bytes.val.length - next.val < remaining := by
          rw [← hrem]; simp only [next]; omega
        obtain ⟨steps, outFlag, bound, run, spec⟩ :=
          ih _ hrem' next (by simp only [next]; omega) rfl
        have hremIff : Remain bytes upper i ↔ Remain bytes upper next := by
          constructor
          · intro h b hb
            apply h
            rw [hdrop]
            exact List.mem_cons_of_mem _ hb
          · intro h b hb
            rw [hdrop] at hb
            rcases List.mem_cons.mp hb with rfl | htail
            · exact good
            · exact h b htail
        refine ⟨steps + 1, outFlag, ?_, ?_, ?_⟩
        · simp only [next] at bound ⊢; omega
        · apply Runs.cont (x' := next)
          · unfold request.component_loop.body
            dsimp only
            rw [ite_eq_left hlt']
            simp only [hidx, bind_ok, hflag]
            rw [ite_eq_left (show flag = true from hflagTrue)]
            simp only [hadd]
            rfl
          · exact run
        · rw [spec, hremIff]
      · have hflagFalse : flag = false := by
          cases flag with
          | false => rfl
          | true => exact absurd (hspec.mp rfl) good
        refine ⟨1, false, by omega, ?_, ?_⟩
        · apply Runs.done
          unfold request.component_loop.body
          rw [ite_eq_left hlt']
          simp only [hidx, bind_ok, hflag]
          rw [ite_eq_right (show flag ≠ true from by simp [hflagFalse])]
        · constructor
          · intro h; cases h
          · intro hremI
            have hmem : bytes.val[i.val] ∈ bytes.val.drop i.val := by
              rw [hdrop]; exact List.mem_cons_self
            exact (good (hremI _ hmem)).elim
    · have hkEq : i.val = bytes.val.length := Nat.le_antisymm hi (Nat.le_of_not_gt hlt)
      have hnot : ¬ (i < Slice.len bytes) := hlt
      refine ⟨1, true, by omega, ?_, ?_⟩
      · apply Runs.done
        unfold request.component_loop.body
        dsimp only
        rw [ite_eq_right hnot]
      · constructor
        · intro _ b hb
          have hnil : bytes.val.drop i.val = [] := by
            rw [hkEq, List.drop_length]
          rw [hnil] at hb
          simp at hb
        · intro _; rfl

theorem component_total_and_exact (bytes : Slice Std.U8) (upper : Bool) :
    ∃ b, request.component bytes upper = .ok b ∧
      (b = true ↔ Component bytes upper) := by
  obtain ⟨emptyFlag, hempty⟩ : ∃ b, core.slice.Slice.is_empty bytes = .ok b :=
    ⟨decide (bytes.val = []), AuthzProof.Primitives.slice_is_empty_exact bytes⟩
  unfold request.component
  simp only [hempty, bind_ok]
  cases emptyFlag with
  | true =>
    have hdec : decide (bytes.val = []) = true := by
      have h := hempty
      rw [AuthzProof.Primitives.slice_is_empty_exact] at h
      exact Result.ok.inj h
    have hemptyVal : bytes.val = [] := of_decide_eq_true hdec
    refine ⟨false, ?_, ?_⟩
    · simp
    constructor
    · intro h; cases h
    · intro hcomp
      rcases hcomp with ⟨first, rest, hcons, _, _⟩
      exact absurd hcons (by simp [hemptyVal])
  | false =>
    have hdec : decide (bytes.val = []) = false := by
      have h := hempty
      rw [AuthzProof.Primitives.slice_is_empty_exact] at h
      exact Result.ok.inj h
    have hnonempty : bytes.val ≠ [] := by
      intro h; rw [h] at hdec; simp at hdec
    have hpos : 0 < bytes.val.length := List.length_pos_iff.mpr hnonempty
    have hidx0 : Slice.index_usize bytes ⟨0, by decide⟩ = .ok bytes.val[0] :=
      Slice.index_usize_of_lt bytes ⟨0, by decide⟩ hpos
    simp only [hidx0, bind_ok]
    by_cases hlower : Lower bytes.val[0]
    · have hlo : 97 ≤ bytes.val[0].val := hlower.1
      have hhi : bytes.val[0].val ≤ 122 := hlower.2
      have hstartLe : (⟨1, by decide⟩ : Std.Usize).val ≤ bytes.val.length := hpos
      obtain ⟨steps, flag, bound, run, spec⟩ :=
        loop_runs bytes upper (bytes.val.length - 1) (⟨1, by decide⟩)
          hstartLe (by simp)
      have hbound : steps ≤ UScalarTy.Usize.size - (⟨1, by decide⟩ : Std.Usize).val := by
        dsimp at bound ⊢
        have := bytes.bound
        omega
      refine ⟨flag, ?_, ?_⟩
      · simp only [Bool.false_eq_true, ite_false]
        simp only [AuthzProof.Primitives.uscalar_le_iff, hlo, hhi, ite_true]
        rw [← run.iterate_eq hbound]
        congr 1
      · rw [spec]
        unfold Component ComponentList Remain
        constructor
        · intro hrem
          refine ⟨bytes.val[0], bytes.val.drop 1, ?_, hlower, ?_⟩
          · have hd := List.drop_eq_getElem_cons (l := bytes.val)
              (i := 0) (h := hpos)
            simpa using hd
          · intro b hb
            exact hrem b (by simpa using hb)
        · rintro ⟨first, rest, hcons, hlowFirst, hrest⟩
          intro b hb
          have hhead : bytes.val[0] = first := by simp [hcons]
          have hrestEq : bytes.val.drop 1 = rest := by
            rw [hcons]; rfl
          rw [hrestEq] at hb
          exact hrest b hb
    · refine ⟨false, ?_, ?_⟩
      · simp only [Bool.false_eq_true, ite_false]
        by_cases h1 : 97 ≤ bytes.val[0].val <;>
          by_cases h2 : bytes.val[0].val ≤ 122 <;>
          simp [AuthzProof.Primitives.uscalar_le_iff, Lower, h1, h2] at hlower ⊢
      · constructor
        · intro h; cases h
        · intro hcomp
          rcases hcomp with ⟨first, rest, hcons, hlowFirst, hrest⟩
          have hfirst : bytes.val[0] = first := by simp [hcons]
          rw [hfirst] at hlower
          exact (hlower hlowFirst).elim

end ComponentFull

-- ---------------------------------------------------------------------------
-- snake: total under an explicit output capacity and exact transformed text.

namespace SnakeFull

private theorem uscalar_eq_of_val_eq {t : UScalarTy} {a b : UScalar t}
    (h : a.val = b.val) : a = b := by
  cases a with | mk av ah =>
  cases b with | mk bv bh =>
  simp only [UScalar.mk.injEq]
  exact h

private theorem slice_eq_of_val_eq {α : Type} {a b : Slice α}
    (h : a.val = b.val) : a = b := by
  cases a with | mk av ah =>
  cases b with | mk bv bh =>
  simp only [Slice.mk.injEq]
  exact h

theorem u8_add32_lt {b : Std.U8} (h1 : 65 ≤ b.val) (h2 : b.val ≤ 90) :
    b.val + 32 < UScalarTy.U8.size := by
  have hb := b.bound
  have hs : UScalarTy.U8.size = 256 := by decide
  rw [hs] at hb ⊢
  omega

def SnakeByte (b : Std.U8) : List Std.U8 :=
  if h : 65 ≤ b.val ∧ b.val ≤ 90 then
    [⟨95, by decide⟩, ⟨b.val + 32, u8_add32_lt h.1 h.2⟩]
  else [b]

def SnakeBytes (xs : List Std.U8) : List Std.U8 := xs.flatMap SnakeByte

private theorem snakeBytes_append (xs ys : List Std.U8) :
    SnakeBytes (xs ++ ys) = SnakeBytes xs ++ SnakeBytes ys := by
  simp [SnakeBytes, List.flatMap_append]

private theorem snakeBytes_length_le (xs : List Std.U8) :
    (SnakeBytes xs).length ≤ 2 * xs.length := by
  induction xs with
  | nil => simp [SnakeBytes]
  | cons b xs ih =>
    have hstep : (SnakeByte b).length ≤ 2 := by
      unfold SnakeByte
      split <;> simp
    have hflat : SnakeBytes (b :: xs) = SnakeByte b ++ SnakeBytes xs := by
      simp [SnakeBytes]
    rw [hflat, List.length_append]
    have : 2 * (b :: xs).length = 2 * (xs.length + 1) := rfl
    omega

private theorem snake_byte_uppercase (b : Std.U8) (h : 65 ≤ b.val ∧ b.val ≤ 90) :
    SnakeByte b =
      [⟨95, by decide⟩, ⟨b.val + 32, u8_add32_lt h.1 h.2⟩] := by
  unfold SnakeByte
  rw [dite_eq_left h]

private theorem snake_byte_other (b : Std.U8) (h : ¬ (65 ≤ b.val ∧ b.val ≤ 90)) :
    SnakeByte b = [b] := by
  unfold SnakeByte
  rw [dite_eq_right h]

private theorem push_ok {α : Type} (v : alloc.vec.Vec α) (x : α)
    (out : alloc.vec.Vec α) (h : out.val = v.val ++ [x]) :
    alloc.vec.Vec.push v x = .ok out :=
  alloc.vec.Vec.push_eq_ok_iff.mpr h

private theorem snake_body_step (bytes : Slice Std.U8) (out : alloc.vec.Vec Std.U8)
    (i : Std.Usize) (hlt : i.val < bytes.val.length)
    (hinv : out.val = SnakeBytes (bytes.val.take i.val))
    (hcap : 2 * bytes.val.length < UScalarTy.Usize.size) :
    ∃ out1 next, request.snake_loop.body bytes out i = .ok (.cont (out1, next)) ∧
      next.val = i.val + 1 ∧ out1.val = SnakeBytes (bytes.val.take next.val) := by
  have hlt' : i < Slice.len bytes := hlt
  have hidx : Slice.index_usize bytes i = .ok bytes.val[i.val] :=
    Slice.index_usize_of_lt bytes i hlt
  let b : Std.U8 := bytes.val[i.val]
  have hbval : b = bytes.val[i.val] := rfl
  have htake : bytes.val.take (i.val + 1) = bytes.val.take i.val ++ [b] := by
    change bytes.val.take (i.val + 1) =
      bytes.val.take i.val ++ [bytes.val[i.val]]
    exact List.take_succ_eq_append_getElem (l := bytes.val) (i := i.val) hlt
  have houtLen : out.val.length ≤ 2 * i.val := by
    rw [hinv]
    have hle := snakeBytes_length_le (bytes.val.take i.val)
    have hlen : (bytes.val.take i.val).length = i.val := by
      simp only [List.length_take]
      omega
    rw [hlen] at hle
    exact hle
  have hnextSafe : i.val + 1 < UScalarTy.Usize.size := by
    have := bytes.bound; omega
  let next : Std.Usize := ⟨i.val + 1, hnextSafe⟩
  have haddI : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok next :=
    UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) hnextSafe
  have hcapAt : 2 * (i.val + 1) ≤ 2 * bytes.val.length := by omega
  by_cases hup : 65 ≤ b.val ∧ b.val ≤ 90
  · have hbUpper : SnakeByte b =
        [⟨95, by decide⟩, ⟨b.val + 32, u8_add32_lt hup.1 hup.2⟩] :=
      snake_byte_uppercase b hup
    let u : Std.U8 := ⟨b.val + 32, u8_add32_lt hup.1 hup.2⟩
    have hadd32Any : ∀ (lit : Std.U8), lit.val = 32 →
        bytes.val[i.val] + lit = Result.ok u := by
      intro lit hlit
      change b + lit = Result.ok u
      have hb : b.val + lit.val < UScalarTy.U8.size := by
        rw [hlit]
        exact u8_add32_lt hup.1 hup.2
      rw [UScalar.add_of_lt b lit hb]
      congr 1
      dsimp [u]
      simp only [UScalar.mk.injEq]
      change b.val + lit.val = b.val + 32
      rw [hlit]
    have room2 : out.val.length + 1 < UScalarTy.Usize.size := by omega
    let out2 : alloc.vec.Vec Std.U8 :=
      ⟨out.val ++ [⟨95, by decide⟩], by
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega⟩
    have hpush1 : out.push (⟨95, by decide⟩ : Std.U8) = Result.ok out2 :=
      alloc.vec.Vec.push_eq_ok_iff.mpr rfl
    have room1 : out2.val.length + 1 < UScalarTy.Usize.size := by
      simp only [out2, List.length_append, List.length_cons, List.length_nil]; omega
    let out1 : alloc.vec.Vec Std.U8 :=
      ⟨out2.val ++ [u], by
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega⟩
    have hpush2 : out2.push u = Result.ok out1 :=
      alloc.vec.Vec.push_eq_ok_iff.mpr rfl
    refine ⟨out1, next, ?_, rfl, ?_⟩
    · unfold request.snake_loop.body
      dsimp only
      rw [ite_eq_left hlt']
      simp only [hidx, bind_ok]
      have hge : 65 ≤ bytes.val[i.val].val := hup.1
      have hle : bytes.val[i.val].val ≤ 90 := hup.2
      simp only [AuthzProof.Primitives.uscalar_le_iff, hge, hle, ite_true]
      simp only [hpush1, hadd32Any, hpush2, haddI, bind_ok]
    · simp [next, out1, out2, hinv, htake, SnakeBytes, hbUpper, List.append_assoc]
      apply uscalar_eq_of_val_eq
      rfl
  · have hnotUpper : SnakeByte b = [b] := snake_byte_other b hup
    have room : out.val.length + 1 < UScalarTy.Usize.size := by omega
    let out1 : alloc.vec.Vec Std.U8 :=
      ⟨out.val ++ [b], by
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega⟩
    have hpush : out.push bytes.val[i.val] = Result.ok out1 :=
      alloc.vec.Vec.push_eq_ok_iff.mpr rfl
    refine ⟨out1, next, ?_, rfl, ?_⟩
    · unfold request.snake_loop.body
      dsimp only
      rw [ite_eq_left hlt']
      simp only [hidx, bind_ok]
      by_cases hge : 65 ≤ bytes.val[i.val].val
      · have hle : ¬ bytes.val[i.val].val ≤ 90 := by intro h; exact hup ⟨hge, h⟩
        simp only [AuthzProof.Primitives.uscalar_le_iff, hge, hle, ite_true, ite_false]
        simp only [hpush, haddI, bind_ok]
      · simp only [AuthzProof.Primitives.uscalar_le_iff, hge, ite_false]
        simp only [hpush, haddI, bind_ok]
    · simp [next, out1, hinv, htake, SnakeBytes, hnotUpper]

private theorem loop_runs (bytes : Slice Std.U8) (remaining : Nat) :
    ∀ (out : alloc.vec.Vec Std.U8) (i : Std.Usize),
      i.val ≤ bytes.val.length →
      bytes.val.length - i.val = remaining →
      out.val = SnakeBytes (bytes.val.take i.val) →
      2 * bytes.val.length < UScalarTy.Usize.size →
      ∃ steps result, steps ≤ bytes.val.length - i.val + 1 ∧
        Runs (fun st => request.snake_loop.body bytes st.1 st.2) (out, i) steps
          (.ok result) ∧
        result.val = SnakeBytes bytes.val := by
  induction remaining using Nat.strongRecOn with
  | ind remaining ih =>
    intro out i hi hrem hinv hcap
    by_cases hlt : i.val < bytes.val.length
    · obtain ⟨out1, next, hbody, hnextVal, hnextInv⟩ :=
        snake_body_step bytes out i hlt hinv hcap
      have hnextLe : next.val ≤ bytes.val.length := by
        rw [hnextVal]; omega
      have hrem' : bytes.val.length - next.val < remaining := by
        rw [← hrem, hnextVal]; omega
      obtain ⟨steps, result, bound, run, hres⟩ :=
        ih (bytes.val.length - next.val) hrem' out1 next hnextLe rfl hnextInv hcap
      refine ⟨steps + 1, result, ?_, ?_, hres⟩
      · omega
      · apply Runs.cont (x' := (out1, next))
        · exact hbody
        · exact run
    · have hkEq : i.val = bytes.val.length := Nat.le_antisymm hi (Nat.le_of_not_gt hlt)
      have hnot : ¬ (i < Slice.len bytes) := hlt
      have htake : bytes.val.take i.val = bytes.val := by
        rw [hkEq]
        exact List.take_of_length_le (Nat.le_refl _)
      refine ⟨1, out, by omega, ?_, ?_⟩
      · apply Runs.done
        unfold request.snake_loop.body
        dsimp only
        rw [ite_eq_right hnot]
      · rw [← htake]
        exact hinv

def SnakeResultSpec (bytes : Slice Std.U8) (text : name.Text) : Prop :=
  (Utf8Valid (SnakeBytes bytes.val) ∧ text.val = SnakeBytes bytes.val) ∨
    (¬ Utf8Valid (SnakeBytes bytes.val) ∧ text.val = [])

theorem snake_total_and_exact (bytes : Slice Std.U8)
    (hcap : 2 * bytes.val.length < UScalarTy.Usize.size) :
    ∃ text, request.snake bytes = .ok text ∧
      SnakeResultSpec bytes text := by
  let out0 : alloc.vec.Vec Std.U8 := alloc.vec.Vec.new Std.U8
  have hnew : out0.val = SnakeBytes (bytes.val.take (⟨0, by decide⟩ : Std.Usize).val) := by
    simp [out0, SnakeBytes]
  obtain ⟨steps, out, hbound, run, hout⟩ :=
    loop_runs bytes bytes.val.length out0 (⟨0, by decide⟩)
      (Nat.zero_le _) (by simp) hnew hcap
  have hb : steps ≤ UScalarTy.Usize.size - (⟨0, by decide⟩ : Std.Usize).val := by
    dsimp at hbound ⊢
    have := bytes.bound
    omega
  have hloop : request.snake_loop bytes out0 (⟨0, by decide⟩ : Std.Usize) = .ok out :=
    run.iterate_eq hb
  have hloopAny : ∀ (j : Std.Usize), j.val = 0 →
      request.snake_loop bytes (alloc.vec.Vec.new Std.U8) j = .ok out := by
    intro j hj
    have hjEq : j = (⟨0, by decide⟩ : Std.Usize) := by
      apply uscalar_eq_of_val_eq
      change j.val = 0
      exact hj
    rw [hjEq]
    exact hloop
  let s : Slice Std.U8 := alloc.vec.Vec.deref out
  have hsVal : s.val = SnakeBytes bytes.val := hout
  rcases AuthzProof.Utf8.parse_total s with ⟨valid, hparse⟩ | ⟨invalid, hparse⟩
  · refine ⟨out, ?_, ?_⟩
    · unfold request.snake
      simp only [hloopAny, bind_ok]
      have hparse' : name.Text.parse (alloc.vec.Vec.deref out) =
          .ok (.Ok s) := by simpa [s] using hparse
      rw [hparse']
      rfl
    · left
      exact ⟨by simpa [hsVal] using valid, hsVal⟩
  · let emptyText : name.Text := (Str.ofBytes []).bytes
    refine ⟨emptyText, ?_, ?_⟩
    · unfold request.snake
      simp only [hloopAny, bind_ok]
      have hparse' : name.Text.parse (alloc.vec.Vec.deref out) =
          .ok (.Err name.NameError.InvalidUtf8) := by simpa [s] using hparse
      rw [hparse']
      rw [AuthzProof.textFrom]
      congr 1
    · right
      refine ⟨by simpa [hsVal] using invalid, rfl⟩

end SnakeFull

-- ---------------------------------------------------------------------------
-- dotted_path: exactness on dot-separated `component` segments.

namespace DottedPathFull

open Lexical

def SplitAux : List Std.U8 → List Std.U8 → List (List Std.U8)
  | [], cur => [cur.reverse]
  | b :: bs, cur =>
      if b.val = 46 then cur.reverse :: SplitAux bs []
      else SplitAux bs (b :: cur)

def SplitDots (xs : List Std.U8) : List (List Std.U8) := SplitAux xs []

def GoodSegments (segs : List (List Std.U8)) (upper : Bool) : Prop :=
  ∀ seg ∈ segs, ComponentList seg upper

private theorem splitAux_nodot (xs cur : List Std.U8)
    (hnd : ∀ b ∈ xs, b.val ≠ 46) :
    SplitAux xs cur = [cur.reverse ++ xs] := by
  induction xs generalizing cur with
  | nil => simp [SplitAux]
  | cons b xs ih =>
    have hb : b.val ≠ 46 := hnd b (List.mem_cons_self)
    have hxs : ∀ x ∈ xs, x.val ≠ 46 := by
      intro x hx
      exact hnd x (List.mem_cons_of_mem b hx)
    simp only [SplitAux, hb, ite_false]
    rw [ih (b :: cur) hxs]
    simp [List.reverse_cons, List.append_assoc]

private theorem splitDots_nodot (xs : List Std.U8)
    (hnd : ∀ b ∈ xs, b.val ≠ 46) :
    SplitDots xs = [xs] := by
  unfold SplitDots
  simpa using splitAux_nodot xs [] hnd

private theorem splitAux_dot_cons (cur : List Std.U8) (d : Std.U8)
    (rest : List Std.U8) (hd : d.val = 46) :
    SplitAux (d :: rest) cur = cur.reverse :: SplitAux rest [] := by
  simp only [SplitAux, hd, ite_true]

private theorem splitAux_nodot_dot_cons (pref : List Std.U8)
    (d : Std.U8) (rest : List Std.U8) (cur : List Std.U8)
    (hpref : ∀ b ∈ pref, b.val ≠ 46) (hd : d.val = 46) :
    SplitAux (pref ++ d :: rest) cur =
      (cur.reverse ++ pref) :: SplitAux rest [] := by
  induction pref generalizing cur with
  | nil => simp [splitAux_dot_cons cur d rest hd]
  | cons a ps ih =>
    have ha : a.val ≠ 46 := hpref a List.mem_cons_self
    have hps : ∀ b ∈ ps, b.val ≠ 46 := by
      intro b hb; exact hpref b (List.mem_cons_of_mem a hb)
    have hcons : a :: (ps ++ d :: rest) = (a :: ps) ++ d :: rest := rfl
    rw [← hcons]
    simp only [SplitAux, ha, ite_false]
    rw [ih (a :: cur) hps]
    simp [List.reverse_cons, List.append_assoc]

private theorem splitDots_nodot_dot_cons (pref : List Std.U8) (d : Std.U8)
    (rest : List Std.U8)
    (hpref : ∀ b ∈ pref, b.val ≠ 46) (hd : d.val = 46) :
    SplitDots (pref ++ d :: rest) = pref :: SplitDots rest := by
  unfold SplitDots
  simpa using splitAux_nodot_dot_cons pref d rest [] hpref hd

private theorem splitDots_cons_dot (d : Std.U8) (rest : List Std.U8)
    (hd : d.val = 46) :
    SplitDots (d :: rest) = [] :: SplitDots rest := by
  unfold SplitDots
  simpa using splitAux_dot_cons [] d rest hd

theorem split_at_val_exact {α : Type} (xs : Slice α) (i : Std.Usize)
    (h : i.val ≤ xs.val.length) :
    ∃ left right, core.slice.Slice.split_at xs i = .ok (left, right) ∧
      left.val = xs.val.take i.val ∧ right.val = xs.val.drop i.val := by
  obtain ⟨left, right, hsplit, hconcat, hlen⟩ :=
    Aeneas.Bounded.split_at_spec xs i h
  refine ⟨left, right, hsplit, ?_, ?_⟩
  · have hle : i.val ≤ left.val.length := by omega
    have htake : xs.val.take i.val = left.val := by
      rw [← hconcat]
      rw [List.take_append_of_le_length hle]
      exact List.take_of_length_le (by omega)
    exact htake.symm
  · have hle : i.val ≤ left.val.length := by omega
    have hdrop : xs.val.drop i.val = right.val := by
      rw [← hconcat]
      rw [List.drop_append_of_le_length hle]
      rw [← hlen, List.drop_length]
      rfl
    exact hdrop.symm

def NoDotRange (bytes : Slice Std.U8) (start i : Std.Usize) : Prop :=
  ∀ b ∈ (bytes.val.drop start.val).take (i.val - start.val), b.val ≠ 46

def StateGood (bytes : Slice Std.U8) (start i : Std.Usize) : Prop :=
  i.val > bytes.val.length ∨
    (i.val ≤ bytes.val.length ∧
      GoodSegments (SplitDots (bytes.val.drop start.val)) false)

private theorem uscalar_eq_of_val_eq {t : UScalarTy} {a b : UScalar t}
    (h : a.val = b.val) : a = b := by
  cases a with | mk av ah =>
  cases b with | mk bv bh =>
  simp only [UScalar.mk.injEq]
  exact h

private theorem component_check (bytes : Slice Std.U8) (start i : Std.Usize)
    (hstart : start.val ≤ i.val) (hi : i.val ≤ bytes.val.length)
    (_hnd : NoDotRange bytes start i) :
    ∃ (left tail : Slice Std.U8) (off : Std.Usize) (part rest : Slice Std.U8) (b : Bool),
      core.slice.Slice.split_at bytes start = Result.ok (left, tail) ∧
      i - start = Result.ok off ∧
      core.slice.Slice.split_at tail off = Result.ok (part, rest) ∧
      request.component part false = Result.ok b ∧
      (b = true ↔
        ComponentList ((bytes.val.drop start.val).take (i.val - start.val)) false) := by
  have hsubSafe : i.val - start.val < UScalarTy.Usize.size := by
    have := i.bound; omega
  let off : Std.Usize := ⟨i.val - start.val, hsubSafe⟩
  have hsub : i - start = Result.ok off := by
    have h := UScalar.sub_of_le i start hstart
    rw [h]
  have hstartLe : start.val ≤ bytes.val.length := Nat.le_trans hstart hi
  obtain ⟨left, tail, hsplit1, _, htailVal⟩ :=
    split_at_val_exact bytes start hstartLe
  have hoffLe : off.val ≤ tail.val.length := by
    rw [htailVal, List.length_drop]
    dsimp [off]
    omega
  obtain ⟨part, rest, hsplit2, hpartVal, _⟩ :=
    split_at_val_exact tail off hoffLe
  have hpartEq : part.val =
      (bytes.val.drop start.val).take (i.val - start.val) := by
    rw [hpartVal, htailVal]
  obtain ⟨b, hcomp, hspec⟩ := ComponentFull.component_total_and_exact part false
  refine ⟨left, tail, off, part, rest, b, hsplit1, hsub, hsplit2, hcomp, ?_⟩
  rw [hspec]
  unfold Component
  rw [hpartEq]

private theorem goodSegments_cons (d : List Std.U8) (rest : List (List Std.U8))
    (upper : Bool) :
    GoodSegments (d :: rest) upper ↔ ComponentList d upper ∧ GoodSegments rest upper := by
  constructor
  · intro h
    refine ⟨h d List.mem_cons_self, ?_⟩
    intro seg hseg
    exact h seg (List.mem_cons_of_mem d hseg)
  · rintro ⟨hd, hrest⟩ seg hseg
    rcases List.mem_cons.mp hseg with rfl | htail
    · exact hd
    · exact hrest seg htail


private theorem drop_start_decomp (bytes : Slice Std.U8) (start i : Std.Usize)
    (hstart : start.val ≤ i.val) :
    bytes.val.drop start.val =
      (bytes.val.drop start.val).take (i.val - start.val) ++ bytes.val.drop i.val := by
  have h := List.take_append_drop (i.val - start.val) (bytes.val.drop start.val)
  rw [List.drop_drop] at h
  have hsum : start.val + (i.val - start.val) = i.val := by omega
  rw [hsum] at h
  exact h.symm

private theorem drop_i_cons (bytes : Slice Std.U8) (i : Std.Usize)
    (hi : i.val < bytes.val.length) :
    bytes.val.drop i.val = bytes.val[i.val] :: bytes.val.drop (i.val + 1) :=
  List.drop_eq_getElem_cons (l := bytes.val) (i := i.val) (h := hi)

private theorem splitDots_drop_start_end (bytes : Slice Std.U8) (start i : Std.Usize)
    (hstart : start.val ≤ i.val) (hieq : i.val = bytes.val.length)
    (hnd : NoDotRange bytes start i) :
    SplitDots (bytes.val.drop start.val) = [bytes.val.drop start.val] := by
  have htake : (bytes.val.drop start.val).take (i.val - start.val) =
      bytes.val.drop start.val := by
    have hlen : (bytes.val.drop start.val).length = i.val - start.val := by
      rw [List.length_drop]; omega
    exact List.take_of_length_le (by omega)
  have hnod : ∀ b ∈ bytes.val.drop start.val, b.val ≠ 46 := by
    intro b hb
    apply hnd b
    rwa [htake]
  exact splitDots_nodot _ hnod

private theorem splitDots_drop_start_dot (bytes : Slice Std.U8) (start i next : Std.Usize)
    (hstart : start.val ≤ i.val) (hi : i.val < bytes.val.length)
    (hnext : next.val = i.val + 1)
    (hnd : NoDotRange bytes start i) (hdot : bytes.val[i.val].val = 46) :
    SplitDots (bytes.val.drop start.val) =
      ((bytes.val.drop start.val).take (i.val - start.val)) ::
        SplitDots (bytes.val.drop next.val) := by
  have hdecomp := drop_start_decomp bytes start i hstart
  have hdropi := drop_i_cons bytes i hi
  have hlhs : bytes.val.drop start.val =
      ((bytes.val.drop start.val).take (i.val - start.val)) ++
        bytes.val[i.val] :: bytes.val.drop (i.val + 1) :=
    hdecomp.trans (congrArg
      (fun xs => ((bytes.val.drop start.val).take (i.val - start.val)) ++ xs)
      hdropi)
  calc
    SplitDots (bytes.val.drop start.val) =
        SplitDots (((bytes.val.drop start.val).take (i.val - start.val)) ++
          bytes.val[i.val] :: bytes.val.drop (i.val + 1)) := congrArg SplitDots hlhs
    _ = ((bytes.val.drop start.val).take (i.val - start.val)) ::
          SplitDots (bytes.val.drop (i.val + 1)) :=
        splitDots_nodot_dot_cons _ _ _ (by intro x hx; exact hnd x hx) hdot
    _ = ((bytes.val.drop start.val).take (i.val - start.val)) ::
          SplitDots (bytes.val.drop next.val) := by rw [hnext]

private theorem add_one_any (i next : Std.Usize) (hnextVal : next.val = i.val + 1) :
    ∀ (one : Std.Usize), one.val = 1 → i + one = Result.ok next := by
  intro one hone
  have hsum : i.val + one.val < UScalarTy.Usize.size := by
    rw [hone]
    rw [← hnextVal]
    exact next.bound
  rw [UScalar.add_of_lt i one hsum]
  exact congrArg Result.ok (uscalar_eq_of_val_eq (by
    change i.val + one.val = next.val
    rw [hone, hnextVal]))

private theorem sub_eq_ok (i start off : Std.Usize) (hoff : off.val = i.val - start.val)
    (hstart : start.val ≤ i.val) : i - start = Result.ok off := by
  have h := UScalar.sub_of_le i start hstart
  rw [h]
  exact congrArg Result.ok (uscalar_eq_of_val_eq (by
    change i.val - start.val = off.val
    exact hoff.symm))

private theorem goodSegments_one (seg : List Std.U8) (upper : Bool) :
    GoodSegments [seg] upper ↔ ComponentList seg upper := by
  constructor
  · intro h; exact h seg List.mem_cons_self
  · intro h x hx
    rcases List.mem_singleton.mp hx with rfl
    exact h

private theorem noDotRange_self (bytes : Slice Std.U8) (i : Std.Usize) :
    NoDotRange bytes i i := by
  intro b hb
  have hnil : (bytes.val.drop i.val).take (i.val - i.val) = [] := by
    simp
  rw [hnil] at hb
  simp at hb

private theorem noDotRange_next (bytes : Slice Std.U8) (start i next : Std.Usize)
    (hstart : start.val ≤ i.val) (hnext : next.val = i.val + 1)
    (hi : i.val < bytes.val.length)
    (hnd : NoDotRange bytes start i)
    (hnotdot : bytes.val[i.val].val ≠ 46) :
    NoDotRange bytes start next := by
  intro b hb
  have hoffLt : i.val - start.val < (bytes.val.drop start.val).length := by
    rw [List.length_drop]; omega
  have htake := List.take_succ_eq_append_getElem
    (l := bytes.val.drop start.val) (i := i.val - start.val) hoffLt
  have hsucc : next.val - start.val = (i.val - start.val) + 1 := by omega
  rw [hsucc, htake, List.mem_append] at hb
  rcases hb with hmem | hsingle
  · exact hnd b hmem
  · have hbEq : b = (bytes.val.drop start.val)[i.val - start.val] :=
      List.mem_singleton.mp hsingle
    rw [hbEq]
    have helem : (bytes.val.drop start.val)[i.val - start.val] = bytes.val[i.val] := by
      rw [List.getElem_drop]
      congr 1
      omega
    rw [helem]
    exact hnotdot

private theorem dotted_body_step (bytes : Slice Std.U8)
    (hfits : bytes.val.length + 1 < UScalarTy.Usize.size)
    (start i : Std.Usize)
    (hstart : start.val ≤ i.val)
    (hi1 : i.val ≤ bytes.val.length + 1)
    (hnd : NoDotRange bytes start i) :
    ∃ flow, request.dotted_path_loop.body bytes start i = .ok flow ∧
      match flow with
      | .done flag => flag = true ↔ StateGood bytes start i
      | .cont (st', ix') =>
          st'.val ≤ ix'.val ∧ ix'.val ≤ bytes.val.length + 1 ∧
          NoDotRange bytes st' ix' ∧
          (StateGood bytes start i ↔ StateGood bytes st' ix') ∧
          bytes.val.length + 2 - ix'.val < bytes.val.length + 2 - i.val := by
  by_cases hile : i.val ≤ bytes.val.length
  · have hnextSafe : i.val + 1 < UScalarTy.Usize.size := by omega
    let next : Std.Usize := ⟨i.val + 1, hnextSafe⟩
    have hnextVal : next.val = i.val + 1 := rfl
    have haddAny := add_one_any i next hnextVal
    have hileU : i ≤ Slice.len bytes := hile
    by_cases hlen : i.val = bytes.val.length
    · have hlenU : i = Slice.len bytes := by
        apply uscalar_eq_of_val_eq
        exact hlen
      obtain ⟨left, tail, off, part, rest, b, hsplit1, hsub, hsplit2, hcomp, hspec⟩ :=
        component_check bytes start i hstart hile hnd
      by_cases hb : b = true
      · have hcompList : ComponentList
            ((bytes.val.drop start.val).take (i.val - start.val)) false :=
          hspec.mp hb
        refine ⟨.cont (next, next), ?_, ?_⟩
        · unfold request.dotted_path_loop.body
          rw [ite_eq_left hileU]
          rw [ite_eq_left hlenU]
          simp only [hsplit1, bind_ok, hsub, hsplit2, hcomp, hb, ite_true]
          simp only [haddAny, bind_ok]
        · refine ⟨by show next.val ≤ next.val; omega, by omega, noDotRange_self bytes next, ?_, ?_⟩
          · constructor
            · intro _; left; show next.val > bytes.val.length; omega
            · intro _
              right
              refine ⟨by omega, ?_⟩
              have hsplitEnd := splitDots_drop_start_end bytes start i hstart hlen hnd
              rw [hsplitEnd, goodSegments_one]
              have htakeEq : (bytes.val.drop start.val).take (i.val - start.val) =
                  bytes.val.drop start.val := by
                have hlenDrop : (bytes.val.drop start.val).length = i.val - start.val := by
                  rw [List.length_drop]; omega
                exact List.take_of_length_le (by omega)
              rw [← htakeEq]
              exact hcompList
          · omega
      · have hbf : b = false := by
          cases b with
          | false => rfl
          | true => exact absurd rfl hb
        refine ⟨.done false, ?_, ?_⟩
        · unfold request.dotted_path_loop.body
          rw [ite_eq_left hileU]
          rw [ite_eq_left hlenU]
          simp only [hsplit1, bind_ok, hsub, hsplit2, hcomp, hbf, Bool.false_eq_true,
            ite_false]
        · constructor
          · intro h; cases h
          · intro hgood
            rcases hgood with hgt | ⟨_, hgs⟩
            · omega
            · have hsplitEnd := splitDots_drop_start_end bytes start i hstart hlen hnd
              rw [hsplitEnd, goodSegments_one] at hgs
              have htakeEq : (bytes.val.drop start.val).take (i.val - start.val) =
                  bytes.val.drop start.val := by
                have hlenDrop : (bytes.val.drop start.val).length = i.val - start.val := by
                  rw [List.length_drop]; omega
                exact List.take_of_length_le (by omega)
              rw [← htakeEq] at hgs
              have hbtrue : b = true := hspec.mpr hgs
              rw [hbf] at hbtrue
              cases hbtrue
    · have hilt : i.val < bytes.val.length := by omega
      have hneq : ¬ i = Slice.len bytes := by
        intro h
        apply hlen
        exact congrArg UScalar.val h
      have hidx : Slice.index_usize bytes i = .ok bytes.val[i.val] :=
        Slice.index_usize_of_lt bytes i hilt
      by_cases hdot : bytes.val[i.val].val = 46
      · obtain ⟨left, tail, off, part, rest, b, hsplit1, hsub, hsplit2, hcomp, hspec⟩ :=
          component_check bytes start i hstart hile hnd
        have hsplit := splitDots_drop_start_dot bytes start i next hstart hilt hnextVal hnd hdot
        by_cases hb : b = true
        · have hcompList : ComponentList
              ((bytes.val.drop start.val).take (i.val - start.val)) false :=
            hspec.mp hb
          have hstateIff : StateGood bytes start i ↔ StateGood bytes next next := by
            constructor
            · intro hg
              rcases hg with hgt | ⟨_, hgs⟩
              · omega
              · right
                refine ⟨by omega, ?_⟩
                rw [hsplit] at hgs
                exact ((goodSegments_cons _ _ false).mp hgs).2
            · intro hg
              rcases hg with hgt | ⟨_, hgs⟩
              · omega
              · right
                refine ⟨by omega, ?_⟩
                rw [hsplit]
                exact (goodSegments_cons _ _ false).mpr ⟨hcompList, hgs⟩
          refine ⟨.cont (next, next), ?_, ?_⟩
          · unfold request.dotted_path_loop.body
            dsimp only
            rw [ite_eq_left hileU]
            rw [ite_eq_right hneq]
            simp only [hidx, bind_ok, AuthzProof.Primitives.uscalar_eq_iff, hdot, ite_true]
            simp only [hsplit1, bind_ok, hsub, hsplit2, hcomp, hb, ite_true]
            simp only [haddAny, bind_ok]
          · refine ⟨by show next.val ≤ next.val; omega, by omega,
              noDotRange_self bytes next, hstateIff, by omega⟩
        · have hbf : b = false := by
            cases b with
            | false => rfl
            | true => exact absurd rfl hb
          refine ⟨.done false, ?_, ?_⟩
          · unfold request.dotted_path_loop.body
            dsimp only
            rw [ite_eq_left hileU]
            rw [ite_eq_right hneq]
            simp only [hidx, bind_ok, AuthzProof.Primitives.uscalar_eq_iff, hdot, ite_true]
            simp only [hsplit1, bind_ok, hsub, hsplit2, hcomp, hbf, Bool.false_eq_true,
              ite_false]
          · constructor
            · intro h; cases h
            · intro hgood
              rcases hgood with hgt | ⟨_, hgs⟩
              · omega
              · rw [hsplit] at hgs
                have hcomp := ((goodSegments_cons _ _ false).mp hgs).1
                have hbtrue : b = true := hspec.mpr hcomp
                rw [hbf] at hbtrue
                cases hbtrue
      · refine ⟨.cont (start, next), ?_, ?_⟩
        · unfold request.dotted_path_loop.body
          rw [ite_eq_left hileU]
          rw [ite_eq_right hneq]
          simp only [hidx, bind_ok, AuthzProof.Primitives.uscalar_eq_iff, hdot, ite_false]
          simp only [haddAny, bind_ok]
        · refine ⟨?_, by omega,
            noDotRange_next bytes start i next hstart hnextVal hilt hnd hdot, ?_, by omega⟩
          · show start.val ≤ next.val; omega
          · constructor
            · intro hg
              rcases hg with hgt | ⟨_, hgs⟩
              · omega
              · right
                exact ⟨by omega, hgs⟩
            · intro hg
              rcases hg with hgt | ⟨_, hgs⟩
              · omega
              · right
                exact ⟨hile, hgs⟩
  · refine ⟨.done true, ?_, ?_⟩
    · unfold request.dotted_path_loop.body
      dsimp only
      have hnotleU : ¬ i ≤ Slice.len bytes := by
        intro h
        exact hile h
      rw [ite_eq_right hnotleU]
    · constructor
      · intro _
        left
        omega
      · intro _
        rfl

private theorem dotted_loop_runs (bytes : Slice Std.U8)
    (hfits : bytes.val.length + 1 < UScalarTy.Usize.size)
    (remaining : Nat) :
    ∀ (start i : Std.Usize),
      start.val ≤ i.val →
      i.val ≤ bytes.val.length + 1 →
      NoDotRange bytes start i →
      bytes.val.length + 2 - i.val = remaining →
      ∃ steps flag,
        steps ≤ bytes.val.length + 2 - i.val ∧
        Runs (fun st => request.dotted_path_loop.body bytes st.1 st.2)
          (start, i) steps (.ok flag) ∧
        (flag = true ↔ StateGood bytes start i) := by
  induction remaining using Nat.strongRecOn with
  | ind remaining ih =>
    intro start i hstart hi1 hnd hrem
    obtain ⟨flow, hbody, hspec⟩ :=
      dotted_body_step bytes hfits start i hstart hi1 hnd
    cases flow with
    | done flag =>
      refine ⟨1, flag, ?_, ?_, hspec⟩
      · omega
      · apply Runs.done
        exact hbody
    | cont nextState =>
      rcases nextState with ⟨st', ix'⟩
      rcases hspec with ⟨hstLe, hixLe, hnd', hstateIff, hdec⟩
      have hltRem : bytes.val.length + 2 - ix'.val < remaining := by
        rw [← hrem]
        exact hdec
      obtain ⟨steps, flag, hbound, run, hspec'⟩ :=
        ih (bytes.val.length + 2 - ix'.val) hltRem st' ix'
          hstLe hixLe hnd' rfl
      refine ⟨steps + 1, flag, ?_, ?_, ?_⟩
      · omega
      · apply Runs.cont (x' := (st', ix'))
        · exact hbody
        · exact run
      · rw [hspec']
        exact hstateIff.symm

theorem dotted_path_total_and_exact (bytes : Slice Std.U8)
    (hfits : bytes.val.length + 1 < UScalarTy.Usize.size) :
    ∃ b, request.dotted_path bytes = .ok b ∧
      (b = true ↔ GoodSegments (SplitDots bytes.val) false) := by
  obtain ⟨emptyFlag, hempty⟩ :=
    (show ∃ b, core.slice.Slice.is_empty bytes = .ok b from
      ⟨decide (bytes.val = []), AuthzProof.Primitives.slice_is_empty_exact bytes⟩)
  unfold request.dotted_path
  simp only [hempty, bind_ok]
  cases emptyFlag with
  | true =>
    have hdec : decide (bytes.val = []) = true := by
      have h := hempty
      rw [AuthzProof.Primitives.slice_is_empty_exact] at h
      exact Result.ok.inj h
    have hemptyVal : bytes.val = [] := of_decide_eq_true hdec
    refine ⟨false, ?_, ?_⟩
    · simp
    · constructor
      · intro h; cases h
      · intro hgood
        rw [hemptyVal] at hgood
        unfold GoodSegments at hgood
        have hmem : ([] : List Std.U8) ∈ SplitDots [] := by
          simp [SplitDots, SplitAux]
        have hcomp := hgood [] hmem
        rcases hcomp with ⟨first, rest, hcons, _, _⟩
        cases hcons
  | false =>
    have hdec : decide (bytes.val = []) = false := by
      have h := hempty
      rw [AuthzProof.Primitives.slice_is_empty_exact] at h
      exact Result.ok.inj h
    have hnonempty : bytes.val ≠ [] := by
      intro h; rw [h] at hdec; simp at hdec
    let z : Std.Usize := ⟨0, by decide⟩
    have hzVal : z.val = 0 := rfl
    obtain ⟨steps, flag, hbound, run, hspec⟩ :=
      dotted_loop_runs bytes hfits (bytes.val.length + 2 - z.val)
        z z (by omega) (by omega) (noDotRange_self bytes z) rfl
    have hsteps : steps ≤ UScalarTy.Usize.size - z.val := by
      have hz : z.val = 0 := rfl
      rw [hz] at hbound ⊢
      have := hfits
      omega
    have hloop : request.dotted_path_loop bytes z z = .ok flag :=
      run.iterate_eq hsteps
    have hloopAny : ∀ (s j : Std.Usize), s.val = 0 → j.val = 0 →
        request.dotted_path_loop bytes s j = .ok flag := by
      intro s j hs hj
      have hsEq : s = z := by
        apply uscalar_eq_of_val_eq
        exact hs
      have hjEq : j = z := by
        apply uscalar_eq_of_val_eq
        exact hj
      rw [hsEq, hjEq]
      exact hloop
    refine ⟨flag, ?_, ?_⟩
    · simp only [Bool.false_eq_true, ite_false]
      simp only [hloopAny]
    · rw [hspec]
      have hzero : (⟨0, by decide⟩ : Std.Usize).val = z.val := rfl
      unfold StateGood
      have htake : (bytes.val.drop (⟨0, by decide⟩ : Std.Usize).val).take
          ((⟨0, by decide⟩ : Std.Usize).val - (⟨0, by decide⟩ : Std.Usize).val) = [] := by
        simp
      constructor
      · intro h
        rcases h with hgt | ⟨_, hgs⟩
        · exfalso
          have hpos : 0 < bytes.val.length := List.length_pos_iff.mpr hnonempty
          omega
        · have hdropEq : bytes.val.drop (⟨0, by decide⟩ : Std.Usize).val = bytes.val := by
            simp
          rwa [hdropEq] at hgs
      · intro hgs
        right
        refine ⟨Nat.zero_le _, ?_⟩
        have hdropEq : bytes.val.drop (⟨0, by decide⟩ : Std.Usize).val = bytes.val := by
          simp
        rwa [hdropEq]

end DottedPathFull

-- ---------------------------------------------------------------------------
-- Gateway segment decoding: exact byte tests and `parse_gateway_segment`.

namespace ParseGatewayFull

def RestBytes (part : Slice Std.U8) : Prop := part.val.map UScalar.val = [42, 42]
def SingleBytes (part : Slice Std.U8) : Prop := part.val.map UScalar.val = [42]
def DashBytes (part : Slice Std.U8) : Prop := part.val.map UScalar.val = [45]

private theorem is_rest_bytes_total_and_exact (part : Slice Std.U8) :
    ∃ b, request.is_rest_bytes part = .ok b ∧ (b = true ↔ RestBytes part) := by
  rcases part with ⟨xs, hb⟩
  match xs with
  | [] =>
    unfold request.is_rest_bytes
    have hne : (Slice.len (⟨[], hb⟩ : Slice Std.U8)) ≠ (⟨2, by decide⟩ : Std.Usize) := by
      intro h; have := congrArg UScalar.val h; simp [Slice.len] at this
    have hbn : (Slice.len (⟨[], hb⟩ : Slice Std.U8) !=
        (⟨2, by decide⟩ : Std.Usize)) = true := bne_iff_ne.mpr hne
    simp [hbn, RestBytes]
  | [a] =>
    unfold request.is_rest_bytes
    have hne : (Slice.len (⟨[a], hb⟩ : Slice Std.U8)) ≠ (⟨2, by decide⟩ : Std.Usize) := by
      intro h; have := congrArg UScalar.val h; simp [Slice.len] at this
    have hbn : (Slice.len (⟨[a], hb⟩ : Slice Std.U8) !=
        (⟨2, by decide⟩ : Std.Usize)) = true := bne_iff_ne.mpr hne
    simp [hbn, RestBytes]
  | [a, b] =>
    unfold request.is_rest_bytes
    have hlenEq : Slice.len (⟨[a, b], hb⟩ : Slice Std.U8) =
        (⟨2, by decide⟩ : Std.Usize) := UScalar.val_inj (by rfl)
    simp only [hlenEq, bne_self_eq_false, Bool.false_eq_true, ite_false]
    have h0lt : (0 : Nat) < ([a, b] : List Std.U8).length := by simp
    have h1lt : (1 : Nat) < ([a, b] : List Std.U8).length := by simp
    have hidx0 : Slice.index_usize (⟨[a, b], hb⟩ : Slice Std.U8)
        ⟨0, by decide⟩ = .ok a := by
      simpa using Slice.index_usize_of_lt (⟨[a, b], hb⟩ : Slice Std.U8)
        ⟨0, by decide⟩ h0lt
    have hidx1 : Slice.index_usize (⟨[a, b], hb⟩ : Slice Std.U8)
        ⟨1, by decide⟩ = .ok b := by
      simpa using Slice.index_usize_of_lt (⟨[a, b], hb⟩ : Slice Std.U8)
        ⟨1, by decide⟩ h1lt
    simp only [hidx0, bind_ok, AuthzProof.Primitives.uscalar_eq_iff]
    by_cases ha : a.val = 42
    · by_cases hb' : b.val = 42
      · simp only [ha, hb', ite_true, hidx1, bind_ok, decide_true]
        refine ⟨true, rfl, ?_⟩
        simp [RestBytes, ha, hb']
      · simp only [ha, hb', ite_true, hidx1, bind_ok, decide_false]
        refine ⟨false, rfl, ?_⟩
        constructor
        · intro h; cases h
        · intro h; simp [RestBytes] at h; exact (hb' h.2).elim
    · simp only [ha, ite_false]
      refine ⟨false, rfl, ?_⟩
      constructor
      · intro h; cases h
      · intro h; simp [RestBytes] at h; exact (ha h.1).elim
  | a :: b :: c :: rest =>
    unfold request.is_rest_bytes
    have hne : (Slice.len (⟨a :: b :: c :: rest, hb⟩ : Slice Std.U8)) ≠
        (⟨2, by decide⟩ : Std.Usize) := by
      intro h; have := congrArg UScalar.val h; simp [Slice.len] at this
    have hbn : (Slice.len (⟨a :: b :: c :: rest, hb⟩ : Slice Std.U8) !=
        (⟨2, by decide⟩ : Std.Usize)) = true := bne_iff_ne.mpr hne
    simp [hbn, RestBytes]

private theorem is_single_bytes_total_and_exact (part : Slice Std.U8) :
    ∃ b, request.is_single_bytes part = .ok b ∧ (b = true ↔ SingleBytes part) := by
  rcases part with ⟨xs, hb⟩
  match xs with
  | [] =>
    unfold request.is_single_bytes
    have hne : (Slice.len (⟨[], hb⟩ : Slice Std.U8)) ≠ (⟨1, by decide⟩ : Std.Usize) := by
      intro h; have := congrArg UScalar.val h; simp [Slice.len] at this
    have hbn : (Slice.len (⟨[], hb⟩ : Slice Std.U8) !=
        (⟨1, by decide⟩ : Std.Usize)) = true := bne_iff_ne.mpr hne
    simp [hbn, SingleBytes]
  | [a] =>
    unfold request.is_single_bytes
    have hlenEq : Slice.len (⟨[a], hb⟩ : Slice Std.U8) =
        (⟨1, by decide⟩ : Std.Usize) := UScalar.val_inj (by rfl)
    simp only [hlenEq, bne_self_eq_false, Bool.false_eq_true, ite_false]
    have h0lt : (0 : Nat) < ([a] : List Std.U8).length := by simp
    have hidx0 : Slice.index_usize (⟨[a], hb⟩ : Slice Std.U8)
        ⟨0, by decide⟩ = .ok a := by
      simpa using Slice.index_usize_of_lt (⟨[a], hb⟩ : Slice Std.U8)
        ⟨0, by decide⟩ h0lt
    simp only [hidx0, bind_ok, AuthzProof.Primitives.uscalar_eq_iff]
    by_cases ha : a.val = 42
    · simp only [ha, decide_true]
      refine ⟨true, rfl, ?_⟩
      simp [SingleBytes, ha]
    · simp only [ha, decide_false]
      refine ⟨false, rfl, ?_⟩
      constructor
      · intro h; cases h
      · intro h; simp [SingleBytes] at h; exact (ha h).elim
  | a :: b :: rest =>
    unfold request.is_single_bytes
    have hne : (Slice.len (⟨a :: b :: rest, hb⟩ : Slice Std.U8)) ≠
        (⟨1, by decide⟩ : Std.Usize) := by
      intro h; have := congrArg UScalar.val h; simp [Slice.len] at this
    have hbn : (Slice.len (⟨a :: b :: rest, hb⟩ : Slice Std.U8) !=
        (⟨1, by decide⟩ : Std.Usize)) = true := bne_iff_ne.mpr hne
    simp [hbn, SingleBytes]

private theorem is_dash_bytes_total_and_exact (part : Slice Std.U8) :
    ∃ b, request.is_dash_bytes part = .ok b ∧ (b = true ↔ DashBytes part) := by
  rcases part with ⟨xs, hb⟩
  match xs with
  | [] =>
    unfold request.is_dash_bytes
    have hne : (Slice.len (⟨[], hb⟩ : Slice Std.U8)) ≠ (⟨1, by decide⟩ : Std.Usize) := by
      intro h; have := congrArg UScalar.val h; simp [Slice.len] at this
    have hbn : (Slice.len (⟨[], hb⟩ : Slice Std.U8) !=
        (⟨1, by decide⟩ : Std.Usize)) = true := bne_iff_ne.mpr hne
    simp [hbn, DashBytes]
  | [a] =>
    unfold request.is_dash_bytes
    have hlenEq : Slice.len (⟨[a], hb⟩ : Slice Std.U8) =
        (⟨1, by decide⟩ : Std.Usize) := UScalar.val_inj (by rfl)
    simp only [hlenEq, bne_self_eq_false, Bool.false_eq_true, ite_false]
    have h0lt : (0 : Nat) < ([a] : List Std.U8).length := by simp
    have hidx0 : Slice.index_usize (⟨[a], hb⟩ : Slice Std.U8)
        ⟨0, by decide⟩ = .ok a := by
      simpa using Slice.index_usize_of_lt (⟨[a], hb⟩ : Slice Std.U8)
        ⟨0, by decide⟩ h0lt
    simp only [hidx0, bind_ok, AuthzProof.Primitives.uscalar_eq_iff]
    by_cases ha : a.val = 45
    · simp only [ha, decide_true]
      refine ⟨true, rfl, ?_⟩
      simp [DashBytes, ha]
    · simp only [ha, decide_false]
      refine ⟨false, rfl, ?_⟩
      constructor
      · intro h; cases h
      · intro h; simp [DashBytes] at h; exact (ha h).elim
  | a :: b :: rest =>
    unfold request.is_dash_bytes
    have hne : (Slice.len (⟨a :: b :: rest, hb⟩ : Slice Std.U8)) ≠
        (⟨1, by decide⟩ : Std.Usize) := by
      intro h; have := congrArg UScalar.val h; simp [Slice.len] at this
    have hbn : (Slice.len (⟨a :: b :: rest, hb⟩ : Slice Std.U8) !=
        (⟨1, by decide⟩ : Std.Usize)) = true := bne_iff_ne.mpr hne
    simp [hbn, DashBytes]

instance segmentListDecidable (p : List Std.U8) : Decidable (Segment p) := by
  unfold Segment
  infer_instance

def ParseSegmentSpec (raw : Slice Std.U8) (finish : Std.Usize)
    (p : List Std.U8) (o : Option request.GatewaySegment) : Prop :=
  if p = [] then o = none
  else if p.map UScalar.val = [42, 42] then
    o = (if finish.val = raw.val.length then some .Rest else none)
  else if p.map UScalar.val = [42] then o = some .Single
  else if p.map UScalar.val = [45] ∨ Segment p then
    (Utf8Valid p ∧ ∃ t : name.Text, o = some (.Literal t) ∧ t.val = p) ∨
      (¬ Utf8Valid p ∧ o = none)
  else o = none

private def segmentTail (raw : Slice Std.U8) (finish : Std.Usize)
    (part : Slice Std.U8) : Result (Option request.GatewaySegment) := do
  let b ← core.slice.Slice.is_empty part
  if b
  then Result.ok (none : Option request.GatewaySegment)
  else
    let b1 ← request.is_rest_bytes part
    if b1
    then let i1 := Slice.len raw
         if finish != i1
         then Result.ok (none : Option request.GatewaySegment)
         else Result.ok (some request.GatewaySegment.Rest)
    else
      let b2 ← request.is_single_bytes part
      if b2
      then Result.ok (some request.GatewaySegment.Single)
      else
        let b3 ← request.is_dash_bytes part
        if b3
        then
          let r ← name.Text.parse part
          match r with
          | core.result.Result.Ok value => Result.ok (some (request.GatewaySegment.Literal value))
          | core.result.Result.Err _ => Result.ok (none : Option request.GatewaySegment)
        else
          let b4 ← name.valid_segment part
          if b4
          then
            let r ← name.Text.parse part
            match r with
            | core.result.Result.Ok value => Result.ok (some (request.GatewaySegment.Literal value))
            | core.result.Result.Err _ => Result.ok (none : Option request.GatewaySegment)
          else Result.ok (none : Option request.GatewaySegment)

private theorem parse_segment_part_exact (raw : Slice Std.U8) (finish : Std.Usize)
    (part : Slice Std.U8) :
    ∃ o, segmentTail raw finish part = .ok o ∧
      ParseSegmentSpec raw finish part.val o := by
  by_cases hempty : part.val = []
  · refine ⟨none, ?_, ?_⟩
    · unfold segmentTail
      simp [AuthzProof.Primitives.slice_is_empty_exact, hempty]
    · unfold ParseSegmentSpec
      simp [hempty]
  · have hdec : decide (part.val = []) = false := decide_eq_false hempty
    obtain ⟨b1, hrestEq, hrestSpec⟩ := is_rest_bytes_total_and_exact part
    obtain ⟨b2, hsingleEq, hsingleSpec⟩ := is_single_bytes_total_and_exact part
    obtain ⟨b3, hdashEq, hdashSpec⟩ := is_dash_bytes_total_and_exact part
    obtain ⟨b4, hvalidEq, hvalidSpec⟩ := AuthzProof.segmentTest part
    unfold segmentTail
    simp only [AuthzProof.Primitives.slice_is_empty_exact, hdec, bind_ok,
      Bool.false_eq_true, ite_false]
    cases b1 with
    | true =>
      have hrestMap : part.val.map UScalar.val = [42, 42] := hrestSpec.mp rfl
      by_cases hendLen : finish.val = raw.val.length
      · have heqLen : finish = Slice.len raw := by
          apply DottedPathFull.uscalar_eq_of_val_eq
          exact hendLen
        refine ⟨some .Rest, ?_, ?_⟩
        · simp only [hrestEq, bind_ok, ite_true]
          rw [heqLen]
          simp
        · unfold ParseSegmentSpec
          rw [ite_eq_right hempty, ite_eq_left hrestMap]
          simp [hendLen]
      · have hne : finish ≠ Slice.len raw := by
          intro h
          apply hendLen
          exact congrArg UScalar.val h
        refine ⟨none, ?_, ?_⟩
        · simp only [hrestEq, bind_ok, ite_true]
          have hbne : (finish != Slice.len raw) = true := bne_iff_ne.mpr hne
          simp only [hbne, ite_true]
        · unfold ParseSegmentSpec
          rw [ite_eq_right hempty, ite_eq_left hrestMap]
          simp [hendLen]
    | false =>
      have hrestNot : part.val.map UScalar.val ≠ [42, 42] := by
        intro h
        have htrue := hrestSpec.mpr h
        cases htrue
      simp only [hrestEq, bind_ok, Bool.false_eq_true, ite_false]
      cases b2 with
      | true =>
        have hsingleMap : part.val.map UScalar.val = [42] := hsingleSpec.mp rfl
        refine ⟨some .Single, ?_, ?_⟩
        · simp only [hsingleEq, bind_ok, ite_true]
        · unfold ParseSegmentSpec
          rw [ite_eq_right hempty, ite_eq_right hrestNot, ite_eq_left hsingleMap]
      | false =>
        have hsingleNot : part.val.map UScalar.val ≠ [42] := by
          intro h
          have htrue := hsingleSpec.mpr h
          cases htrue
        simp only [hsingleEq, bind_ok, Bool.false_eq_true, ite_false]
        cases b3 with
        | true =>
          have hdashMap : part.val.map UScalar.val = [45] := hdashSpec.mp rfl
          rcases AuthzProof.Utf8.parse_total part with ⟨valid, hparse⟩ | ⟨invalid, hparse⟩
          · refine ⟨some (.Literal part), ?_, ?_⟩
            · simp only [hdashEq, bind_ok, ite_true]
              rw [hparse]
              rfl
            · unfold ParseSegmentSpec
              rw [ite_eq_right hempty, ite_eq_right hrestNot, ite_eq_right hsingleNot,
                  ite_eq_left (Or.inl hdashMap)]
              left
              exact ⟨valid, part, rfl, rfl⟩
          · refine ⟨none, ?_, ?_⟩
            · simp only [hdashEq, bind_ok, ite_true]
              rw [hparse]
              rfl
            · unfold ParseSegmentSpec
              rw [ite_eq_right hempty, ite_eq_right hrestNot, ite_eq_right hsingleNot,
                  ite_eq_left (Or.inl hdashMap)]
              right
              exact ⟨invalid, rfl⟩
        | false =>
          have hdashNot : part.val.map UScalar.val ≠ [45] := by
            intro h
            have htrue := hdashSpec.mpr h
            cases htrue
          simp only [hdashEq, bind_ok, Bool.false_eq_true, ite_false]
          cases b4 with
          | true =>
            have hseg : Segment part.val := hvalidSpec.mp rfl
            rcases AuthzProof.Utf8.parse_total part with ⟨valid, hparse⟩ | ⟨invalid, hparse⟩
            · refine ⟨some (.Literal part), ?_, ?_⟩
              · simp only [hvalidEq, bind_ok, ite_true]
                rw [hparse]
                rfl
              · unfold ParseSegmentSpec
                rw [ite_eq_right hempty, ite_eq_right hrestNot, ite_eq_right hsingleNot,
                    ite_eq_left (Or.inr hseg)]
                left
                exact ⟨valid, part, rfl, rfl⟩
            · refine ⟨none, ?_, ?_⟩
              · simp only [hvalidEq, bind_ok, ite_true]
                rw [hparse]
                rfl
              · unfold ParseSegmentSpec
                rw [ite_eq_right hempty, ite_eq_right hrestNot, ite_eq_right hsingleNot,
                    ite_eq_left (Or.inr hseg)]
                right
                exact ⟨invalid, rfl⟩
          | false =>
            have hsegNot : ¬ Segment part.val := by
              intro h
              have htrue := hvalidSpec.mpr h
              cases htrue
            refine ⟨none, ?_, ?_⟩
            · simp only [hvalidEq, bind_ok, Bool.false_eq_true, ite_false]
            · unfold ParseSegmentSpec
              rw [ite_eq_right hempty, ite_eq_right hrestNot, ite_eq_right hsingleNot,
                  ite_eq_right (not_or.mpr ⟨hdashNot, hsegNot⟩)]

theorem parse_gateway_segment_total_and_exact (raw : Slice Std.U8)
    (start finish : Std.Usize) (hstart : start.val ≤ finish.val)
    (hfinish : finish.val ≤ raw.val.length) :
    ∃ o, request.parse_gateway_segment raw start finish = .ok o ∧
      ParseSegmentSpec raw finish
        ((raw.val.drop start.val).take (finish.val - start.val)) o := by
  have hstartLe : start.val ≤ raw.val.length := Nat.le_trans hstart hfinish
  obtain ⟨left, tail, hsplit1, _, htailVal⟩ :=
    DottedPathFull.split_at_val_exact raw start hstartLe
  have hsubSafe : finish.val - start.val < UScalarTy.Usize.size := by
    have := finish.bound; omega
  let off : Std.Usize := ⟨finish.val - start.val, hsubSafe⟩
  have hsub : finish - start = Result.ok off := by
    have h := UScalar.sub_of_le finish start hstart
    rw [h]
  have hoffLe : off.val ≤ tail.val.length := by
    rw [htailVal, List.length_drop]
    dsimp [off]
    omega
  obtain ⟨part, rest, hsplit2, hpartVal, _⟩ :=
    DottedPathFull.split_at_val_exact tail off hoffLe
  have hpartList : part.val =
      (raw.val.drop start.val).take (finish.val - start.val) := by
    rw [hpartVal, htailVal]
  obtain ⟨o, htailExact, hspec⟩ := parse_segment_part_exact raw finish part
  refine ⟨o, ?_, ?_⟩
  · unfold request.parse_gateway_segment
    simp only [hsplit1, bind_ok, hsub, hsplit2]
    exact htailExact
  · rw [← hpartList]
    exact hspec

private theorem add_one_any (i next : Std.Usize) (hnextVal : next.val = i.val + 1) :
    ∀ (one : Std.Usize), one.val = 1 → i + one = Result.ok next := by
  intro one hone
  have hsum : i.val + one.val < UScalarTy.Usize.size := by
    rw [hone]
    rw [← hnextVal]
    exact next.bound
  rw [UScalar.add_of_lt i one hsum]
  exact congrArg Result.ok (DottedPathFull.uscalar_eq_of_val_eq (by
    change i.val + one.val = next.val
    rw [hone, hnextVal]))

private theorem parse_path_step (raw : Slice Std.U8)
    (hfits : raw.val.length + 1 < UScalarTy.Usize.size)
    (out : alloc.vec.Vec request.GatewaySegment) (start i : Std.Usize)
    (hstart : start.val ≤ i.val)
    (hcap : out.val.length ≤ start.val) :
    ∃ flow, request.parse_gateway_path_loop.body raw out start i = .ok flow ∧
      match flow with
      | .done _ => True
      | .cont (out', st', ix') =>
          st'.val ≤ ix'.val ∧ ix'.val ≤ raw.val.length + 1 ∧
          out'.val.length ≤ st'.val ∧
          raw.val.length + 1 - ix'.val < raw.val.length + 1 - i.val := by
  by_cases hile : i.val ≤ raw.val.length
  · have hnextSafe : i.val + 1 < UScalarTy.Usize.size := by omega
    let next : Std.Usize := ⟨i.val + 1, hnextSafe⟩
    have hnextVal : next.val = i.val + 1 := rfl
    have haddAny := add_one_any i next hnextVal
    have hileU : i ≤ Slice.len raw := hile
    by_cases hlen : i.val = raw.val.length
    · have hlenU : i = Slice.len raw := by
        apply DottedPathFull.uscalar_eq_of_val_eq
        exact hlen
      obtain ⟨o, hparse, _⟩ :=
        parse_gateway_segment_total_and_exact raw start i hstart hile
      cases o with
      | none =>
        refine ⟨.done none, ?_, trivial⟩
        unfold request.parse_gateway_path_loop.body
        dsimp only
        rw [ite_eq_left hileU]
        rw [ite_eq_left hlenU]
        simp only [hparse, bind_ok]
      | some seg =>
        have hpushSafe : out.val.length + 1 < UScalarTy.Usize.size := by omega
        let pushed : alloc.vec.Vec request.GatewaySegment :=
          ⟨out.val ++ [seg], by
            simp only [List.length_append, List.length_cons, List.length_nil]
            omega⟩
        have hpush : out.push seg = Result.ok pushed :=
          alloc.vec.Vec.push_eq_ok_iff.mpr rfl
        refine ⟨.cont (pushed, next, next), ?_, ?_⟩
        · unfold request.parse_gateway_path_loop.body
          dsimp only
          rw [ite_eq_left hileU]
          rw [ite_eq_left hlenU]
          simp only [hparse, bind_ok]
          simp only [hpush, bind_ok]
          simp only [haddAny, bind_ok]
        · refine ⟨by show next.val ≤ next.val; omega, by omega, ?_, by omega⟩
          show pushed.val.length ≤ next.val
          simp only [pushed, next, List.length_append, List.length_cons, List.length_nil]
          omega
    · have hilt : i.val < raw.val.length := by omega
      have hneq : ¬ i = Slice.len raw := by
        intro h
        apply hlen
        exact congrArg UScalar.val h
      have hidx : Slice.index_usize raw i = .ok raw.val[i.val] :=
        Slice.index_usize_of_lt raw i hilt
      by_cases hslash : raw.val[i.val].val = 47
      · obtain ⟨o, hparse, _⟩ :=
          parse_gateway_segment_total_and_exact raw start i hstart hile
        cases o with
        | none =>
          refine ⟨.done none, ?_, trivial⟩
          unfold request.parse_gateway_path_loop.body
          dsimp only
          rw [ite_eq_left hileU]
          rw [ite_eq_right hneq]
          simp only [hidx, bind_ok, AuthzProof.Primitives.uscalar_eq_iff, hslash, ite_true]
          simp only [hparse, bind_ok]
        | some seg =>
          have hpushSafe : out.val.length + 1 < UScalarTy.Usize.size := by omega
          let pushed : alloc.vec.Vec request.GatewaySegment :=
            ⟨out.val ++ [seg], by
              simp only [List.length_append, List.length_cons, List.length_nil]
              omega⟩
          have hpush : out.push seg = Result.ok pushed :=
            alloc.vec.Vec.push_eq_ok_iff.mpr rfl
          refine ⟨.cont (pushed, next, next), ?_, ?_⟩
          · unfold request.parse_gateway_path_loop.body
            dsimp only
            rw [ite_eq_left hileU]
            rw [ite_eq_right hneq]
            simp only [hidx, bind_ok, AuthzProof.Primitives.uscalar_eq_iff, hslash, ite_true]
            simp only [hparse, bind_ok]
            simp only [hpush, bind_ok]
            simp only [haddAny, bind_ok]
          · refine ⟨by show next.val ≤ next.val; omega, by omega, ?_, by omega⟩
            show pushed.val.length ≤ next.val
            simp only [pushed, next, List.length_append, List.length_cons, List.length_nil]
            omega
      · refine ⟨.cont (out, start, next), ?_, ?_⟩
        · unfold request.parse_gateway_path_loop.body
          dsimp only
          rw [ite_eq_left hileU]
          rw [ite_eq_right hneq]
          simp only [hidx, bind_ok, AuthzProof.Primitives.uscalar_eq_iff, hslash, ite_false]
          simp only [haddAny, bind_ok]
        · refine ⟨by omega, by omega, hcap, by omega⟩
  · refine ⟨.done (some out), ?_, trivial⟩
    unfold request.parse_gateway_path_loop.body
    dsimp only
    have hnotleU : ¬ i ≤ Slice.len raw := by
      intro h
      exact hile h
    rw [ite_eq_right hnotleU]

private theorem loop_total_by_rank_aux {σ β : Type} [LoopBound σ]
    (body : σ → Result (ControlFlow σ β)) (Inv : σ → Prop) (rank : σ → Nat)
    (hInv : ∀ x, Inv x → ∀ y, body x = .ok (.cont y) → Inv y)
    (hfit : ∀ x, Inv x → rank x + 1 ≤ LoopBound.steps x)
    (hbody : ∀ x, Inv x → ∃ flow, body x = .ok flow)
    (hrank : ∀ x y, Inv x → body x = .ok (.cont y) → rank y < rank x) :
    ∀ x, Inv x → Total (loop body x) := by
  have hrun : ∀ n, ∀ x, Inv x → rank x = n →
      ∃ m y, m ≤ rank x + 1 ∧ Runs body x m (.ok y) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro x hx hrankx
      obtain ⟨flow, hflow⟩ := hbody x hx
      cases flow with
      | done y => exact ⟨1, y, by omega, .done hflow⟩
      | cont y =>
        have hy : Inv y := hInv x hx y hflow
        have hlt : rank y < rank x := hrank x y hx hflow
        obtain ⟨m, z, hm, run⟩ := ih (rank y) (by omega) y hy rfl
        exact ⟨m + 1, z, by omega, .cont hflow run⟩
  intro x hx
  obtain ⟨m, y, hm, run⟩ := hrun (rank x) x hx rfl
  have hle : m ≤ LoopBound.steps x := Nat.le_trans hm (hfit x hx)
  exact ⟨y, by simpa [loop] using run.iterate_eq hle⟩

theorem parse_gateway_path_loop_total (raw : Slice Std.U8)
    (hfits : raw.val.length + 1 < UScalarTy.Usize.size)
    (out : alloc.vec.Vec request.GatewaySegment) (start i : Std.Usize)
    (hstart : start.val ≤ i.val)
    (hi1 : i.val ≤ raw.val.length + 1)
    (hcap : out.val.length ≤ start.val) :
    Total (request.parse_gateway_path_loop raw out start i) := by
  let body : (alloc.vec.Vec request.GatewaySegment × Std.Usize × Std.Usize) →
      Result (ControlFlow (alloc.vec.Vec request.GatewaySegment × Std.Usize × Std.Usize)
        (Option (alloc.vec.Vec request.GatewaySegment))) :=
    fun x => request.parse_gateway_path_loop.body raw x.1 x.2.1 x.2.2
  let Inv : (alloc.vec.Vec request.GatewaySegment × Std.Usize × Std.Usize) → Prop :=
    fun x => x.2.1.val ≤ x.2.2.val ∧ x.2.2.val ≤ raw.val.length + 1 ∧
      x.1.val.length ≤ x.2.1.val
  let rank : (alloc.vec.Vec request.GatewaySegment × Std.Usize × Std.Usize) → Nat :=
    fun x => raw.val.length + 1 - x.2.2.val
  have hstep : ∀ x, Inv x → ∃ flow, body x = .ok flow ∧
      match flow with
      | .done _ => True
      | .cont (out', st', ix') =>
          st'.val ≤ ix'.val ∧ ix'.val ≤ raw.val.length + 1 ∧
          out'.val.length ≤ st'.val ∧
          raw.val.length + 1 - ix'.val < raw.val.length + 1 - x.2.2.val := by
    rintro ⟨out, st, ix⟩ hx
    rcases hx with ⟨hs, hi, hc⟩
    simpa [body, rank] using parse_path_step raw hfits out st ix hs hc
  have hbody : ∀ x, Inv x → ∃ flow, body x = .ok flow := by
    intro x hx
    obtain ⟨flow, h, _⟩ := hstep x hx
    exact ⟨flow, h⟩
  have hInv : ∀ x, Inv x → ∀ y, body x = .ok (.cont y) → Inv y := by
    intro x hx y hcont
    obtain ⟨flow, h, hspec⟩ := hstep x hx
    rw [hcont] at h
    cases h
    exact ⟨hspec.1, hspec.2.1, hspec.2.2.1⟩
  have hrank : ∀ x y, Inv x → body x = .ok (.cont y) → rank y < rank x := by
    intro x y hx hcont
    obtain ⟨flow, h, hspec⟩ := hstep x hx
    rw [hcont] at h
    cases h
    exact hspec.2.2.2
  have hfit : ∀ x, Inv x → rank x + 1 ≤ LoopBound.steps x := by
    intro x hx
    rcases x with ⟨out, st, ix⟩
    rcases hx with ⟨hs, hi, hc⟩
    dsimp only at hs hi hc
    change (raw.val.length + 1 - ix.val) + 1 ≤ UScalarTy.Usize.size - st.val
    have hle1 : raw.val.length + 1 - ix.val + 1 ≤ raw.val.length + 2 - st.val := by
      omega
    have hle2 : raw.val.length + 2 ≤ UScalarTy.Usize.size := by
      have := hfits; omega
    have hle3 : raw.val.length + 2 - st.val ≤ UScalarTy.Usize.size - st.val :=
      Nat.sub_le_sub_right hle2 st.val
    exact Nat.le_trans hle1 hle3
  exact loop_total_by_rank_aux body Inv rank hInv hfit hbody hrank
    (out, start, i) ⟨hstart, hi1, hcap⟩

theorem parse_gateway_path_total (raw : Slice Std.U8)
    (hfits : raw.val.length + 1 < UScalarTy.Usize.size) :
    Total (request.parse_gateway_path raw) := by
  obtain ⟨emptyFlag, hempty⟩ :=
    (show ∃ b, core.slice.Slice.is_empty raw = .ok b from
      ⟨decide (raw.val = []), AuthzProof.Primitives.slice_is_empty_exact raw⟩)
  unfold request.parse_gateway_path
  simp only [hempty, bind_ok]
  cases emptyFlag with
  | true => exact ⟨none, rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    have hcap : (alloc.vec.Vec.new request.GatewaySegment).val.length ≤
        (⟨0, by decide⟩ : Std.Usize).val := by simp
    exact parse_gateway_path_loop_total raw hfits
      (alloc.vec.Vec.new request.GatewaySegment) (⟨0, by decide⟩) (⟨0, by decide⟩)
      (by decide) (Nat.zero_le _) hcap


private theorem slice_eq_of_val_eq {α : Type} {a b : Slice α}
    (h : a.val = b.val) : a = b := by
  cases a with | mk av ah =>
  cases b with | mk bv bh =>
  simp only [Slice.mk.injEq]
  exact h

private theorem uscalar_bne_eq_true_iff {t : UScalarTy} (a b : UScalar t) :
    (a != b) = true ↔ a.val ≠ b.val := by
  rw [bne_iff_ne]
  constructor
  · intro h hv; exact h (UScalar.val_inj hv)
  · intro hv h; exact hv (congrArg UScalar.val h)

private theorem new_push_ok (seg : request.GatewaySegment) :
    ∃ v : alloc.vec.Vec request.GatewaySegment,
      (alloc.vec.Vec.new request.GatewaySegment).push seg = Result.ok v := by
  refine ⟨⟨[seg], ?_⟩, alloc.vec.Vec.push_eq_ok_iff.mpr rfl⟩
  show 1 < UScalarTy.Usize.size
  decide


private theorem push_field_total (fields : alloc.vec.Vec request.GatewayField)
    (field : request.GatewayField)
    (hroom : fields.val.length + 1 < UScalarTy.Usize.size) :
    ∃ out : alloc.vec.Vec request.GatewayField,
      fields.push field = Result.ok out ∧ out.val.length = fields.val.length + 1 := by
  let out : alloc.vec.Vec request.GatewayField :=
    ⟨fields.val ++ [field], by
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega⟩
  refine ⟨out, alloc.vec.Vec.push_eq_ok_iff.mpr rfl, ?_⟩
  simp [out]

private theorem sub_one_any (depth out : Std.Usize) (hout : out.val = depth.val - 1)
    (hpos : 1 ≤ depth.val) :
    ∀ (one : Std.Usize), one.val = 1 → depth - one = Result.ok out := by
  intro one hone
  have hle : one.val ≤ depth.val := by omega
  have h := UScalar.sub_of_le depth one hle
  rw [h]
  apply congrArg Result.ok
  apply DottedPathFull.uscalar_eq_of_val_eq
  change depth.val - one.val = out.val
  rw [hone, hout]

theorem parse_gateway_template_part_total (stem : Slice Std.U8)
    (start finish : Std.Usize) (hstart : start.val ≤ finish.val)
    (hfinish : finish.val ≤ stem.val.length)
    (hcap : 2 * stem.val.length + 2 < UScalarTy.Usize.size) :
    Total (request.parse_gateway_template_part stem start finish) := by
  by_cases heq : finish.val = start.val
  · have heqU : finish = start := by
      apply DottedPathFull.uscalar_eq_of_val_eq
      exact heq
    exact ⟨none, by
      unfold request.parse_gateway_template_part
      simp [heqU]⟩
  · have hneqU : finish ≠ start := by
      intro h; exact heq (congrArg UScalar.val h)
    have hstartLt : start.val < finish.val := by omega
    have hstartLe : start.val ≤ stem.val.length := Nat.le_trans hstart hfinish
    obtain ⟨left, tail, hsplit1, _, htailVal⟩ :=
      DottedPathFull.split_at_val_exact stem start hstartLe
    have hsubSafe : finish.val - start.val < UScalarTy.Usize.size := by
      have := finish.bound; omega
    let off : Std.Usize := ⟨finish.val - start.val, hsubSafe⟩
    have hsub : finish - start = Result.ok off := by
      have h := UScalar.sub_of_le finish start hstart
      rw [h]
    have hoffLe : off.val ≤ tail.val.length := by
      rw [htailVal, List.length_drop]
      dsimp [off]
      omega
    obtain ⟨part, rest, hsplit2, hpartVal, _⟩ :=
      DottedPathFull.split_at_val_exact tail off hoffLe
    have hpartList : part.val =
        (stem.val.drop start.val).take (finish.val - start.val) := by
      rw [hpartVal, htailVal]
    have hpartLen : part.val.length = finish.val - start.val := by
      rw [hpartList, List.length_take]
      rw [List.length_drop]
      omega
    have hpartPos : 0 < part.val.length := by omega
    have hidx0 : Slice.index_usize part (⟨0, by decide⟩ : Std.Usize) =
        .ok part.val[0] := by
      simpa using Slice.index_usize_of_lt part (⟨0, by decide⟩ : Std.Usize) hpartPos
    unfold request.parse_gateway_template_part
    rw [ite_eq_right hneqU]
    simp only [hsplit1, bind_ok, hsub, hsplit2]
    simp only [hidx0, bind_ok]
    by_cases hbrace : part.val[0].val = 123
    · simp only [AuthzProof.Primitives.uscalar_eq_iff, hbrace, ite_true]
      by_cases hlt2 : part.val.length < 2
      · simp only [AuthzProof.Primitives.uscalar_lt_iff, Slice.len, hlt2, ite_true]
        exact ⟨none, rfl⟩
      · have hge2 : 2 ≤ part.val.length := by omega
        simp only [AuthzProof.Primitives.uscalar_lt_iff, Slice.len, hlt2, ite_false]
        let offLast : Std.Usize :=
          ⟨part.val.length - 1, by have := part.bound; omega⟩
        have hsubAny : ∀ (n1 n2 : Std.Usize), n1.val = part.val.length → n2.val = 1 →
            n1 - n2 = Result.ok offLast := by
          intro n1 n2 h1 h2
          have hle : n2.val ≤ n1.val := by omega
          have h := UScalar.sub_of_le n1 n2 hle
          rw [h]
          apply congrArg Result.ok
          apply DottedPathFull.uscalar_eq_of_val_eq
          change n1.val - n2.val = offLast.val
          rw [h1, h2]
        have hlastLt : offLast.val < part.val.length := by
          dsimp [offLast]; omega
        have hidxLast : Slice.index_usize part offLast = .ok part.val[offLast.val] :=
          Slice.index_usize_of_lt part offLast hlastLt
        simp only [hsubAny, bind_ok, hidxLast, bind_ok]
        by_cases hlast : part.val[offLast.val].val = 125
        · simp only [uscalar_bne_eq_true_iff, hlast]
          simp
          let innerLeft : Slice Std.U8 := ⟨part.val.take 1, by
            have hle : (part.val.take 1).length ≤ 1 := by
              rw [List.length_take]
              exact Nat.min_le_left _ _
            have h1 : 1 < UScalarTy.Usize.size := by decide
            exact Nat.lt_of_le_of_lt hle h1⟩
          let innerTail : Slice Std.U8 := ⟨part.val.drop 1, by
            have hle : (part.val.drop 1).length ≤ part.val.length := by
              rw [List.length_drop]; omega
            exact Nat.lt_of_le_of_lt hle part.bound⟩
          have hsplitInner1 : core.slice.Slice.split_at part (⟨1, by decide⟩ : Std.Usize) =
              .ok (innerLeft, innerTail) := by
            have hstartLe : (⟨1, by decide⟩ : Std.Usize).val ≤ part.val.length := by
              show 1 ≤ part.val.length; omega
            obtain ⟨l, r, hs, hl, hr⟩ := DottedPathFull.split_at_val_exact part
              (⟨1, by decide⟩ : Std.Usize) hstartLe
            have hlEq : l = innerLeft := by
              apply slice_eq_of_val_eq
              exact hl
            have hrEq : r = innerTail := by
              apply slice_eq_of_val_eq
              exact hr
            rw [← hlEq, ← hrEq]
            exact hs
          simp only [hsplitInner1, bind_ok]
          let offInner : Std.Usize :=
            ⟨part.val.length - 2, by have := part.bound; omega⟩
          have hsubInnerAny : ∀ (n1 n2 : Std.Usize),
              n1.val = part.val.length → n2.val = 2 → n1 - n2 = Result.ok offInner := by
            intro n1 n2 h1 h2
            have hle : n2.val ≤ n1.val := by omega
            have h := UScalar.sub_of_le n1 n2 hle
            rw [h]
            apply congrArg Result.ok
            apply DottedPathFull.uscalar_eq_of_val_eq
            change n1.val - n2.val = offInner.val
            rw [h1, h2]
          have hoffInnerLe : offInner.val ≤ innerTail.val.length := by
            dsimp [offInner, innerTail]
            rw [List.length_drop]
            omega
          obtain ⟨inside, insideRest, hsplitInner2, hinsideVal, _⟩ :=
            DottedPathFull.split_at_val_exact innerTail offInner hoffInnerLe
          simp only [hsubInnerAny, bind_ok, hsplitInner2, bind_ok]
          obtain ⟨eq, hfindEq, hfindLe⟩ :=
            GatewaySearch.find_byte_ok inside (⟨61, by decide⟩ : Std.U8)
          simp only [hfindEq, bind_ok]
          obtain ⟨fieldName, rest, hsplitField, hfieldNameVal, hrestVal⟩ :=
            DottedPathFull.split_at_val_exact inside eq hfindLe
          simp only [hsplitField, bind_ok]
          have hpartLeStem : part.val.length ≤ stem.val.length := by
            rw [hpartList, List.length_take, List.length_drop]
            omega
          have hinsideLePart : inside.val.length ≤ part.val.length := by
            rw [hinsideVal, List.length_take]
            dsimp [innerTail]
            rw [List.length_drop]
            omega
          have hfieldLeStem : fieldName.val.length ≤ stem.val.length := by
            rw [hfieldNameVal, List.length_take]
            omega
          have hsnakeCap : 2 * fieldName.val.length < UScalarTy.Usize.size := by omega
          obtain ⟨name1, hsnakeEq, _⟩ :=
            SnakeFull.snake_total_and_exact fieldName hsnakeCap
          simp only [hsnakeEq, bind_ok]
          have hdotCap : fieldName.val.length + 1 < UScalarTy.Usize.size := by omega
          obtain ⟨b, hdotEq, _⟩ :=
            DottedPathFull.dotted_path_total_and_exact fieldName hdotCap
          simp only [hdotEq, bind_ok]
          by_cases hb : b = true
          · simp only [hb, ite_true]
            have hnameEmpty := AuthzProof.textIsEmpty name1
            simp only [hnameEmpty, bind_ok]
            by_cases hemptyName : name1.val = []
            · have hdec : decide (name1.val = []) = true := decide_eq_true hemptyName
              simp only [hdec, ite_true]
              exact ⟨none, rfl⟩
            · have hdec : decide (name1.val = []) = false := decide_eq_false hemptyName
              simp only [hdec, Bool.false_eq_true, ite_false]
              obtain ⟨emptyRestFlag, hemptyRestEq⟩ :=
                (show ∃ b, core.slice.Slice.is_empty rest = Result.ok b from
                  ⟨decide (rest.val = []),
                    AuthzProof.Primitives.slice_is_empty_exact rest⟩)
              simp only [hemptyRestEq, bind_ok]
              by_cases hemptyRest : rest.val = []
              · have hrestDec : emptyRestFlag = true := by
                  have h := hemptyRestEq
                  rw [AuthzProof.Primitives.slice_is_empty_exact] at h
                  rw [decide_eq_true hemptyRest] at h
                  exact (Result.ok.inj h).symm
                simp only [hrestDec, ite_true]
                obtain ⟨v, hpv⟩ := new_push_ok request.GatewaySegment.Single
                simp only [hpv, bind_ok]
                exact ⟨some { «name» := name1, path := v }, rfl⟩
              · have hrestDec : emptyRestFlag = false := by
                  have h := hemptyRestEq
                  rw [AuthzProof.Primitives.slice_is_empty_exact] at h
                  rw [decide_eq_false hemptyRest] at h
                  exact (Result.ok.inj h).symm
                simp only [hrestDec, Bool.false_eq_true, ite_false]
                have hrestPos : 0 < rest.val.length := List.length_pos_iff.mpr hemptyRest
                have hsplitRest1 : ∃ l r, core.slice.Slice.split_at rest
                    (⟨1, by decide⟩ : Std.Usize) = .ok (l, r) ∧
                    l.val = rest.val.take 1 ∧ r.val = rest.val.drop 1 := by
                  apply DottedPathFull.split_at_val_exact rest
                  show 1 ≤ rest.val.length; omega
                obtain ⟨leftR, rawPath, hsplitRestEq, _, hrawVal⟩ := hsplitRest1
                simp only [hsplitRestEq, bind_ok]
                have hrestLePart : rest.val.length ≤ part.val.length := by
                  rw [hrestVal, List.length_drop, hinsideVal, List.length_take]
                  dsimp [innerTail]
                  rw [List.length_drop]
                  omega
                have hrawLe : rawPath.val.length ≤ stem.val.length := by
                  rw [hrawVal, List.length_drop]
                  omega
                have hpathCap : rawPath.val.length + 1 < UScalarTy.Usize.size := by omega
                obtain ⟨o, hpathEq⟩ := parse_gateway_path_total rawPath hpathCap
                simp only [hpathEq, bind_ok]
                cases o with
                | none => exact ⟨none, rfl⟩
                | some s =>
                  exact ⟨some { «name» := name1, path := s }, rfl⟩
          · have hbf : b = false := by
              cases b with
              | false => rfl
              | true => exact absurd rfl hb
            simp only [hbf, Bool.false_eq_true, ite_false]
            exact ⟨none, rfl⟩
        · simp [AuthzProof.Primitives.uscalar_eq_iff, hlast]
          exact ⟨none, rfl⟩
    · have hbraceNe : part.val[0] ≠ (⟨123, by decide⟩ : Std.U8) := by
        intro h; apply hbrace; exact congrArg UScalar.val h
      simp only [hbraceNe, ite_false]
      obtain ⟨litFlag, hlitEq, _⟩ := LiteralPart.literal_part_total_and_exact part
      by_cases hlit : litFlag = true
      · simp only [hlitEq, bind_ok, hlit, ite_true]
        obtain ⟨parsed, hparse⟩ := text_parse_total part
        rw [hparse]
        simp only [bind_ok]
        cases parsed with
        | Err error => exact ⟨none, rfl⟩
        | Ok lit =>
          let path : alloc.vec.Vec request.GatewaySegment :=
            ⟨[request.GatewaySegment.Literal lit], by
              show 1 < UScalarTy.Usize.size
              decide⟩
          have hpush : (alloc.vec.Vec.new request.GatewaySegment).push
              (request.GatewaySegment.Literal lit) = Result.ok path :=
            alloc.vec.Vec.push_eq_ok_iff.mpr rfl
          simp only [hpush, bind_ok]
          rw [AuthzProof.textFrom]
          let t : name.Text := (Str.ofBytes []).bytes
          refine ⟨some { «name» := t, path := path }, ?_⟩
          simp only [t, path]
          congr 1
      · have hlitFalse : litFlag = false := by
          cases litFlag with
          | false => rfl
          | true => exact absurd rfl hlit
        simp only [hlitEq, bind_ok, hlitFalse, Bool.false_eq_true, ite_false]
        exact ⟨none, rfl⟩

private theorem parse_fields_step (stem : Slice Std.U8)
    (hcap : 2 * stem.val.length + 2 < UScalarTy.Usize.size)
    (fields : alloc.vec.Vec request.GatewayField) (depth part_start i : Std.Usize)
    (hdepth : depth.val ≤ 1) (hps : part_start.val ≤ i.val)
    (hi : i.val ≤ stem.val.length + 1)
    (hfields : fields.val.length ≤ part_start.val) :
    ∃ flow, request.parse_gateway_fields_loop.body stem fields depth part_start i =
        .ok flow ∧
      match flow with
      | .done _ => True
      | .cont (fields', depth', part_start', i') =>
          depth'.val ≤ 1 ∧ part_start'.val ≤ i'.val ∧
          i'.val ≤ stem.val.length + 1 ∧ fields'.val.length ≤ part_start'.val ∧
          stem.val.length + 1 - i'.val < stem.val.length + 1 - i.val := by
  have hsizeRoom : stem.val.length + 1 < UScalarTy.Usize.size := by omega
  have hroomFields : ∀ (f : alloc.vec.Vec request.GatewayField),
      f.val.length ≤ part_start.val → f.val.length + 1 < UScalarTy.Usize.size := by
    intro f hf
    omega
  by_cases hile : i.val ≤ stem.val.length
  · have hileU : i ≤ Slice.len stem := hile
    have hnextSafe : i.val + 1 < UScalarTy.Usize.size := by omega
    let next : Std.Usize := ⟨i.val + 1, hnextSafe⟩
    have hnextVal : next.val = i.val + 1 := rfl
    have haddAny := add_one_any i next hnextVal
    by_cases hlen : i.val = stem.val.length
    · have hlenU : i = Slice.len stem := by
        apply DottedPathFull.uscalar_eq_of_val_eq
        exact hlen
      obtain ⟨o, hparse⟩ :=
        parse_gateway_template_part_total stem part_start i hps hile hcap
      cases o with
      | none =>
        refine ⟨.done none, ?_, trivial⟩
        unfold request.parse_gateway_fields_loop.body
        dsimp only
        rw [ite_eq_left hileU]
        rw [ite_eq_left hlenU]
        simp only [hparse, bind_ok]
      | some field =>
        obtain ⟨fields1, hpush, hlenF⟩ :=
          push_field_total fields field (hroomFields fields hfields)
        refine ⟨.cont (fields1, depth, next, next), ?_, ?_⟩
        · unfold request.parse_gateway_fields_loop.body
          dsimp only
          rw [ite_eq_left hileU]
          rw [ite_eq_left hlenU]
          simp only [hparse, bind_ok]
          simp only [hpush, bind_ok]
          simp only [haddAny, bind_ok]
          have hnotlt : ¬ i < Slice.len stem := by
            show ¬ i.val < stem.val.length
            omega
          simp only [hnotlt, ite_false]
        · refine ⟨hdepth, ?_, by omega, ?_, by omega⟩
          · show next.val ≤ next.val; omega
          · show fields1.val.length ≤ next.val
            rw [hlenF]; omega
    · have hilt : i.val < stem.val.length := by omega
      have hneqU : ¬ i = Slice.len stem := by
        intro h; exact hlen (congrArg UScalar.val h)
      let x : Std.U8 := stem.val[i.val]
      have hidx : Slice.index_usize stem i = .ok x := by
        have h := Slice.index_usize_of_lt stem i hilt
        rw [h]
      have hiltU : i < Slice.len stem := hilt
      by_cases hslash : x.val = 47
      · have hnot123 : x ≠ (⟨123, by decide⟩ : Std.U8) := by
          intro h; have hv := congrArg UScalar.val h; rw [hslash] at hv
          exact absurd hv (by decide)
        have hnot125 : x ≠ (⟨125, by decide⟩ : Std.U8) := by
          intro h; have hv := congrArg UScalar.val h; rw [hslash] at hv
          exact absurd hv (by decide)
        by_cases hd0 : depth.val = 0
        · obtain ⟨o, hparse⟩ :=
            parse_gateway_template_part_total stem part_start i hps hile hcap
          cases o with
          | none =>
            refine ⟨.done none, ?_, trivial⟩
            unfold request.parse_gateway_fields_loop.body
            dsimp only
            rw [ite_eq_left hileU]
            rw [ite_eq_right hneqU]
            simp [AuthzProof.Primitives.uscalar_eq_iff, hidx, hiltU, hslash, hd0, hparse]
          | some field =>
            obtain ⟨fields1, hpush, hlenF⟩ :=
              push_field_total fields field (hroomFields fields hfields)
            refine ⟨.cont (fields1, depth, next, next), ?_, ?_⟩
            · unfold request.parse_gateway_fields_loop.body
              dsimp only
              rw [ite_eq_left hileU]
              rw [ite_eq_right hneqU]
              simp [AuthzProof.Primitives.uscalar_eq_iff, hidx, hiltU, hslash, hd0,
                hparse, hpush, haddAny]
            · refine ⟨hdepth, ?_, by omega, ?_, by omega⟩
              · show next.val ≤ next.val; omega
              · show fields1.val.length ≤ next.val
                rw [hlenF]; omega
        · have hdepthPos : 1 ≤ depth.val := by omega
          refine ⟨.cont (fields, depth, part_start, next), ?_, ?_⟩
          · unfold request.parse_gateway_fields_loop.body
            dsimp only
            rw [ite_eq_left hileU]
            rw [ite_eq_right hneqU]
            simp [AuthzProof.Primitives.uscalar_eq_iff, hidx, hiltU, hslash, hd0, haddAny]
          · refine ⟨hdepth, by omega, by omega, hfields, by omega⟩
      · have hnotSlash123 := hslash
        by_cases hbrace : x.val = 123
        · have hdepthAddSafe : depth.val + 1 < UScalarTy.Usize.size := by
            have := depth.bound; omega
          let depth1 : Std.Usize := ⟨depth.val + 1, hdepthAddSafe⟩
          have hdepth1Val : depth1.val = depth.val + 1 := rfl
          have hdepthAddAny := add_one_any depth depth1 hdepth1Val
          by_cases hd0 : depth.val = 0
          · have hd1cond : ¬ (⟨1, by decide⟩ : Std.Usize) < depth1 := by
              change ¬ (1 : Nat) < depth1.val
              rw [hdepth1Val]; omega
            refine ⟨.cont (fields, depth1, part_start, next), ?_, ?_⟩
            · unfold request.parse_gateway_fields_loop.body
              dsimp only
              rw [ite_eq_left hileU]
              rw [ite_eq_right hneqU]
              simp [AuthzProof.Primitives.uscalar_eq_iff, hidx, hiltU, hbrace,
                hd0, hdepthAddAny, hd1cond, haddAny]
            · refine ⟨by show depth1.val ≤ 1; omega, by omega, by omega, hfields, by omega⟩
          · have hd1 : depth.val = 1 := by omega
            have hcond : (⟨1, by decide⟩ : Std.Usize) < depth1 := by
              change (1 : Nat) < depth1.val
              rw [hdepth1Val]; omega
            refine ⟨.done none, ?_, trivial⟩
            unfold request.parse_gateway_fields_loop.body
            dsimp only
            rw [ite_eq_left hileU]
            rw [ite_eq_right hneqU]
            simp [AuthzProof.Primitives.uscalar_eq_iff, hidx, hiltU, hbrace,
              hd1, hdepthAddAny, hcond]
        · by_cases hclose : x.val = 125
          · by_cases hd0 : depth.val = 0
            · refine ⟨.done none, ?_, trivial⟩
              unfold request.parse_gateway_fields_loop.body
              dsimp only
              rw [ite_eq_left hileU]
              rw [ite_eq_right hneqU]
              simp [AuthzProof.Primitives.uscalar_eq_iff, hidx, hiltU,
                hclose, hd0]
            · have hdepthPos : 1 ≤ depth.val := by omega
              let offDepth : Std.Usize :=
                ⟨depth.val - 1, by have := depth.bound; omega⟩
              have hsubAny := sub_one_any depth offDepth rfl hdepthPos
              have hdepthNe : depth ≠ (⟨0, by decide⟩ : Std.Usize) := by
                intro h; exact hd0 (congrArg UScalar.val h)
              refine ⟨.cont (fields, offDepth, part_start, next), ?_, ?_⟩
              · unfold request.parse_gateway_fields_loop.body
                dsimp only
                rw [ite_eq_left hileU]
                rw [ite_eq_right hneqU]
                simp [AuthzProof.Primitives.uscalar_eq_iff, hidx, hiltU,
                  hclose, hdepthNe, hsubAny, haddAny]
              · refine ⟨by show offDepth.val ≤ 1; dsimp [offDepth]; omega,
                  by omega, by omega, hfields, by omega⟩
          · refine ⟨.cont (fields, depth, part_start, next), ?_, ?_⟩
            · unfold request.parse_gateway_fields_loop.body
              dsimp only
              rw [ite_eq_left hileU]
              rw [ite_eq_right hneqU]
              simp [AuthzProof.Primitives.uscalar_eq_iff, hidx, hiltU, hslash, hbrace,
                hclose, haddAny]
            · refine ⟨hdepth, by omega, by omega, hfields, by omega⟩
  · refine ⟨.done (if depth != (⟨0, by decide⟩ : Std.Usize) then none else some fields), ?_, trivial⟩
    unfold request.parse_gateway_fields_loop.body
    dsimp only
    have hnotleU : ¬ i ≤ Slice.len stem := by
      intro h; exact hile h
    rw [ite_eq_right hnotleU]
    by_cases hb : (depth != (⟨0, by decide⟩ : Std.Usize)) = true
    · simp [hb]
    · have hbf : (depth != (⟨0, by decide⟩ : Std.Usize)) = false := by
        cases h : (depth != (⟨0, by decide⟩ : Std.Usize)) <;> simp_all
      simp [hbf]

theorem parse_gateway_fields_loop_total (stem : Slice Std.U8)
    (hcap : 2 * stem.val.length + 2 < UScalarTy.Usize.size)
    (fields : alloc.vec.Vec request.GatewayField) (depth part_start i : Std.Usize)
    (hdepth : depth.val ≤ 1) (hps : part_start.val ≤ i.val)
    (hi : i.val ≤ stem.val.length + 1)
    (hfields : fields.val.length ≤ part_start.val) :
    Total (request.parse_gateway_fields_loop stem fields depth part_start i) := by
  let body : (alloc.vec.Vec request.GatewayField × Std.Usize × Std.Usize × Std.Usize) →
      Result (ControlFlow (alloc.vec.Vec request.GatewayField × Std.Usize × Std.Usize × Std.Usize)
        (Option (alloc.vec.Vec request.GatewayField))) :=
    fun x => request.parse_gateway_fields_loop.body stem x.1 x.2.1 x.2.2.1 x.2.2.2
  let Inv : (alloc.vec.Vec request.GatewayField × Std.Usize × Std.Usize × Std.Usize) → Prop :=
    fun x => x.2.1.val ≤ 1 ∧ x.2.2.1.val ≤ x.2.2.2.val ∧
      x.2.2.2.val ≤ stem.val.length + 1 ∧ x.1.val.length ≤ x.2.2.1.val
  let rank : (alloc.vec.Vec request.GatewayField × Std.Usize × Std.Usize × Std.Usize) → Nat :=
    fun x => stem.val.length + 1 - x.2.2.2.val
  have hstep : ∀ x, Inv x → ∃ flow, body x = .ok flow ∧
      match flow with
      | .done _ => True
      | .cont (f', d', ps', i') =>
          d'.val ≤ 1 ∧ ps'.val ≤ i'.val ∧ i'.val ≤ stem.val.length + 1 ∧
          f'.val.length ≤ ps'.val ∧
          stem.val.length + 1 - i'.val < stem.val.length + 1 - x.2.2.2.val := by
    rintro ⟨f, d, ps, ix⟩ hx
    rcases hx with ⟨hd, hpp, hix, hf⟩
    simpa [body, rank] using parse_fields_step stem hcap f d ps ix hd hpp hix hf
  have hbody : ∀ x, Inv x → ∃ flow, body x = .ok flow := by
    intro x hx
    obtain ⟨flow, h, _⟩ := hstep x hx
    exact ⟨flow, h⟩
  have hInv : ∀ x, Inv x → ∀ y, body x = .ok (.cont y) → Inv y := by
    intro x hx y hcont
    obtain ⟨flow, h, hspec⟩ := hstep x hx
    rw [hcont] at h
    cases h
    exact ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1⟩
  have hrank : ∀ x y, Inv x → body x = .ok (.cont y) → rank y < rank x := by
    intro x y hx hcont
    obtain ⟨flow, h, hspec⟩ := hstep x hx
    rw [hcont] at h
    cases h
    exact hspec.2.2.2.2
  have hfit : ∀ x, Inv x → rank x + 1 ≤ LoopBound.steps x := by
    intro x hx
    rcases x with ⟨f, d, ps, ix⟩
    rcases hx with ⟨hd, hpp, hix, hf⟩
    dsimp only at hd hpp hix hf
    change (stem.val.length + 1 - ix.val) + 1 ≤ UScalarTy.Usize.size - d.val
    have := hcap
    omega
  exact loop_total_by_rank_aux body Inv rank hInv hfit hbody hrank
    (fields, depth, part_start, i) ⟨hdepth, hps, hi, hfields⟩

theorem parse_gateway_fields_total (stem : Slice Std.U8)
    (hcap : 2 * stem.val.length + 2 < UScalarTy.Usize.size) :
    Total (request.parse_gateway_fields stem) := by
  unfold request.parse_gateway_fields
  apply parse_gateway_fields_loop_total stem hcap
  · show (⟨0, by decide⟩ : Std.Usize).val ≤ 1
    decide
  · show (⟨0, by decide⟩ : Std.Usize).val ≤ (⟨0, by decide⟩ : Std.Usize).val
    omega
  · show (0 : Nat) ≤ stem.val.length + 1
    omega
  · show (alloc.vec.Vec.new request.GatewayField).val.length ≤
      (⟨0, by decide⟩ : Std.Usize).val
    simp


theorem gateway_parse_total (method rpc template : name.Text)
    (hcap : 2 * template.val.length + 2 < UScalarTy.Usize.size) :
    Total (request.Gateway.parse method rpc template) := by
  by_cases hemptyVal : template.val = []
  · refine ⟨none, ?_⟩
    unfold request.Gateway.parse
    simp [AuthzProof.textAsBytes, AuthzProof.Primitives.slice_is_empty_exact, hemptyVal]
  · have hpos : 0 < template.val.length := List.length_pos_iff.mpr hemptyVal
    have hidx0 : Slice.index_usize template (⟨0, by decide⟩ : Std.Usize) =
        .ok template.val[0] :=
      Slice.index_usize_of_lt template (⟨0, by decide⟩ : Std.Usize) hpos
    by_cases hslashVal : template.val[0].val = 47
    · let first : Std.U8 := template.val[0]
      let restList : List Std.U8 := template.val.drop 1
      have htemplate : template.val = first :: restList := by
        have hd := List.drop_eq_getElem_cons (l := template.val) (i := 0) hpos
        simpa [first, restList] using hd
      have hfirst : first.val = 47 := hslashVal
      have hstartLe1 : (⟨1, by decide⟩ : Std.Usize).val ≤ template.val.length := by
        show 1 ≤ template.val.length; omega
      obtain ⟨head, rest, hsplit1, _, hrestVal⟩ :=
        DottedPathFull.split_at_val_exact template (⟨1, by decide⟩ : Std.Usize) hstartLe1
      obtain ⟨colon, hfind, hcolonLe⟩ :=
        GatewaySearch.find_byte_ok rest (⟨58, by decide⟩ : Std.U8)
      have hrestLe : rest.val.length ≤ template.val.length := by
        rw [hrestVal, List.length_drop]; omega
      have hcapRest : 2 * rest.val.length + 2 < UScalarTy.Usize.size := by omega
      obtain ⟨fieldsResult, hfields⟩ := parse_gateway_fields_total rest hcapRest
      obtain ⟨bodyResult, hbody⟩ := GatewayParseExtra.match_raw_body_total template
      by_cases hcolonLt : colon.val < rest.val.length
      · have hcolon : colon < Slice.len rest := hcolonLt
        obtain ⟨left, right, hsplitColon, hleftVal, hrightVal⟩ :=
          DottedPathFull.split_at_val_exact rest colon hcolonLe
        have hleftLe : left.val.length ≤ template.val.length := by
          rw [hleftVal, List.length_take]; omega
        have hcapLeft : 2 * left.val.length + 2 < UScalarTy.Usize.size := by omega
        have hrightPos : 0 < right.val.length := by
          rw [hrightVal, List.length_drop]; omega
        have hsplitTailLe : (⟨1, by decide⟩ : Std.Usize).val ≤ right.val.length := by
          show 1 ≤ right.val.length; omega
        obtain ⟨afterLeft, afterRight, hsplitTail, _, _⟩ :=
          DottedPathFull.split_at_val_exact right (⟨1, by decide⟩ : Std.Usize) hsplitTailLe
        let parts : Slice Std.U8 × Slice Std.U8 := (left, right)
        let afterColon : Slice Std.U8 × Slice Std.U8 := (afterLeft, afterRight)
        obtain ⟨camel, hcamel, _⟩ :=
          CamelSuffix.camel_suffix_total_and_exact afterColon.2
        obtain ⟨suffixResult, htext⟩ := parse_text_opt_total afterColon.2
        obtain ⟨colonFields, hcolonFields⟩ := parse_gateway_fields_total parts.1 hcapLeft
        obtain ⟨colonBody, hcolonBody⟩ := GatewayParseExtra.match_raw_body_total template
        have hcolonEq := GatewayParseFull.gateway_parse_colon method rpc template
          first restList head rest colon parts afterColon camel suffixResult
          colonFields colonBody hfirst htemplate hsplit1 hfind hcolon
          hsplitColon hsplitTail hcamel htext hcolonFields hcolonBody
        rw [hcolonEq]
        unfold GatewayParseFull.colonParseOutcome
        cases camel <;> cases colonFields <;> cases colonBody <;> exact ⟨_, rfl⟩
      · have hcolon : ¬ (colon < Slice.len rest) := hcolonLt
        have hno := GatewayParseFull.gateway_parse_no_colon method rpc template
          first restList head rest colon hfirst htemplate hsplit1 hfind hcolon
          fieldsResult hfields bodyResult hbody
        rw [hno]
        cases fieldsResult <;> cases bodyResult <;> exact ⟨_, rfl⟩
    · have hne : template.val[0] ≠ (⟨47, by decide⟩ : Std.U8) := by
        intro h; exact hslashVal (congrArg UScalar.val h)
      have hbneTrue : (template.val[0] != (⟨47, by decide⟩ : Std.U8)) = true :=
        bne_iff_ne.mpr hne
      refine ⟨none, ?_⟩
      unfold request.Gateway.parse
      have hempFalse : core.slice.Slice.is_empty template = Result.ok false := by
        rw [AuthzProof.Primitives.slice_is_empty_exact]
        exact congrArg Result.ok (decide_eq_false hemptyVal)
      simp only [AuthzProof.textAsBytes, bind_ok, hempFalse, Bool.false_eq_true, ite_false,
        hidx0, bind_ok, hbneTrue, ite_true]

end ParseGatewayFull

end AuthzProof.GatewaySchemaComplete
