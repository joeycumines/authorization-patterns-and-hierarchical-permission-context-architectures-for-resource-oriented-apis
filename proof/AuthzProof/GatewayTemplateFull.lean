module
public import AuthzProof.GatewaySchemaComplete
public import AuthzProof.GatewaySchemaParseFull
public import AuthzProof.GatewaySchemaParseFinal
public import AuthzProof.GatewaySchemaParseExact
public import AuthzProof.GatewayTemplateExact
public import AuthzProof.GatewayTemplateProof
public import AuthzProof.GatewayTemplateMain

/-! Supporting exact-outcome lemmas for the full template-part theorem. -/

@[expose] public section
open Aeneas.Bounded authz
open AuthzProof.GatewaySchemaFull
open AuthzProof.GatewaySchemaTotal
open AuthzProof.GatewaySchemaComplete
open AuthzProof.GatewaySchemaParseFull
open AuthzProof.GatewaySchemaParseExact
open AuthzProof.GatewaySchemaParseFinal
open AuthzProof.GatewayTemplateExact
open AuthzProof.GatewayTemplateProof
open AuthzProof.GatewayTemplateMain
namespace AuthzProof.GatewayTemplateFull

private theorem lit61_eq (b : Std.U8) (h : b.val = 61) :
    b = (⟨61, by decide⟩ : Std.U8) := UScalar.val_inj h

theorem firstEqIndex_after_shape (ins : List Std.U8) :
    let after := ins.drop (firstEqIndex ins)
    after = [] ∨ ∃ tail, after = (⟨61, by decide⟩ : Std.U8) :: tail := by
  induction ins with
  | nil => left; rfl
  | cons b bs ih =>
    by_cases hb : b.val = 61
    · right
      refine ⟨bs, ?_⟩
      simp only [firstEqIndex, hb, ite_true, List.drop_zero]
      rw [lit61_eq b hb]
    · simp only [firstEqIndex, hb, ite_false]
      have hdrop : List.drop (1 + firstEqIndex bs) (b :: bs) =
          List.drop (firstEqIndex bs) bs := by
        rw [← List.drop_drop]
        rfl
      rw [hdrop]
      exact ih

theorem firstEqSplit_after_shape {ins before after : List Std.U8}
    (h : FirstEqSplit ins before after) :
    after = [] ∨ ∃ tail, after = (⟨61, by decide⟩ : Std.U8) :: tail := by
  rcases h with ⟨_, rfl⟩
  exact firstEqIndex_after_shape ins

theorem firstAt_after_shape (slice : Slice Std.U8) (idx : Std.Usize)
    (h : FindByteExact.FirstAt slice (⟨61, by decide⟩ : Std.U8) idx) :
    slice.val.drop idx.val = [] ∨
      ∃ tail, slice.val.drop idx.val = (⟨61, by decide⟩ : Std.U8) :: tail := by
  by_cases hlt : idx.val < slice.val.length
  · right
    have hget := h.2.1 hlt
    have hbv : (slice.val[idx.val]'hlt).val = 61 := by
      change (FindByteExact.getByte slice idx.val hlt).val = 61
      rw [hget]
    have hbyte : slice.val[idx.val]'hlt = (⟨61, by decide⟩ : Std.U8) :=
      lit61_eq _ hbv
    refine ⟨slice.val.drop (idx.val + 1), ?_⟩
    rw [List.drop_eq_getElem_cons (l := slice.val) (i := idx.val) (h := hlt), hbyte]
  · have hle := h.1
    have heq : idx.val = slice.val.length := by omega
    left
    rw [List.drop_eq_nil_iff]
    omega

theorem dottedPathExpected_eq_true_iff (part : Slice Std.U8) :
    SemanticOutcomes.dottedPathExpected part = true ↔
      DottedPathFull.GoodSegments (DottedPathFull.SplitDots part.val) false := by
  by_cases h : DottedPathFull.GoodSegments (DottedPathFull.SplitDots part.val) false
  · unfold SemanticOutcomes.dottedPathExpected
    rw [dite_eq_left h]
    simp [h]
  · unfold SemanticOutcomes.dottedPathExpected
    rw [dite_eq_right h]
    simp [h]

private theorem accepted_slice_iff (part : Slice Std.U8) :
    LiteralPart.Accepted part ↔ LiteralListAccepted part.val := by
  unfold LiteralPart.Accepted LiteralPart.Clean LiteralListAccepted LiteralPart.StructuralByte
  simp

theorem literalPartExpected_eq_true_iff (part : Slice Std.U8) :
    SemanticOutcomes.literalPartExpected part = true ↔
      LiteralListAccepted part.val := by
  have hacc := accepted_slice_iff part
  by_cases h : LiteralPart.Accepted part
  · have h' : LiteralListAccepted part.val := hacc.mp h
    unfold SemanticOutcomes.literalPartExpected
    rw [dite_eq_left h]
    simp [h']
  · have h' : ¬ LiteralListAccepted part.val := fun hh => h (hacc.mpr hh)
    unfold SemanticOutcomes.literalPartExpected
    rw [dite_eq_right h]
    simp [h']

theorem snakeExpected_spec (bytes : Slice Std.U8)
    (hcap : 2 * bytes.val.length < UScalarTy.Usize.size) :
    SnakeListSpec bytes.val (SnakeOutcome.snakeExpected bytes) := by
  obtain ⟨text, hparse, hspec⟩ := SnakeFull.snake_total_and_exact bytes hcap
  have heq := SnakeOutcome.snake_eq_expected bytes hcap
  have htext : text = SnakeOutcome.snakeExpected bytes :=
    Result.ok.inj (hparse.symm.trans heq)
  rw [← htext]
  exact hspec

end AuthzProof.GatewayTemplateFull
