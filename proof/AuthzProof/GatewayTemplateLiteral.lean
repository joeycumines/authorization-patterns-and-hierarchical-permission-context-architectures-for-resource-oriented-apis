module
public import AuthzProof.GatewaySchemaComplete
public import AuthzProof.GatewaySchemaParseFull
public import AuthzProof.GatewaySchemaParseFinal
public import AuthzProof.GatewaySchemaParseExact
public import AuthzProof.GatewayTemplateExact
public import AuthzProof.GatewayTemplateProof
public import AuthzProof.GatewayTemplateFull

/-! Exactness of the non-brace (literal) branch of template-part parsing. -/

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
open AuthzProof.GatewayTemplateFull
namespace AuthzProof.GatewayTemplateLiteral

private theorem slice_eq_of_val_eq {α : Type} {a b : Slice α}
    (h : a.val = b.val) : a = b := by
  cases a with | mk av ah =>
  cases b with | mk bv bh =>
  simp only [Slice.mk.injEq]
  exact h

private theorem gatewayField_eq_of_val_eq {f g : request.GatewayField}
    (hn : f.name.val = g.name.val) (hp : f.path.val = g.path.val) : f = g := by
  cases f with | mk fn fp =>
  cases g with | mk gn gp =>
  simp only [request.GatewayField.mk.injEq]
  exact ⟨slice_eq_of_val_eq hn, slice_eq_of_val_eq hp⟩

theorem part_eq_PartList (stem : Slice Std.U8) (start finish : Std.Usize)
    (hstart : start.val ≤ finish.val) (hfinish : finish.val ≤ stem.val.length) :
    ∃ (left tail part rest : Slice Std.U8) (off : Std.Usize),
      core.slice.Slice.split_at stem start = .ok (left, tail) ∧
      finish - start = Result.ok off ∧
      core.slice.Slice.split_at tail off = .ok (part, rest) ∧
      off.val = finish.val - start.val ∧
      part.val = PartList stem start finish := by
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
  refine ⟨left, tail, part, rest, off, hsplit1, hsub, hsplit2, rfl, ?_⟩
  rw [hpartVal, htailVal]
  rfl

private def literalBranch (part : Slice Std.U8) : Result (Option request.GatewayField) := do
  let b ← request.literal_part part
  if b
  then
    let r ← name.Text.parse part
    match r with
    | core.result.Result.Ok lit =>
      let path ← alloc.vec.Vec.push
        (alloc.vec.Vec.new request.GatewaySegment)
        (request.GatewaySegment.Literal lit)
      let t ← name.Text.Insts.CoreConvertFromShared0Str.from (Str.ofBytes [])
      Result.ok (some { «name» := t, path := path })
    | core.result.Result.Err _ =>
      Result.ok (none : Option request.GatewayField)
  else Result.ok (none : Option request.GatewayField)

private theorem textParseExpected_ok (part : Slice Std.U8) (hvalid : Utf8Valid part.val) :
    SemanticOutcomes.textParseExpected part = .Ok part := by
  unfold SemanticOutcomes.textParseExpected
  rw [dite_eq_left hvalid]

private theorem textParseExpected_err (part : Slice Std.U8) (hinvalid : ¬ Utf8Valid part.val) :
    SemanticOutcomes.textParseExpected part = .Err .InvalidUtf8 := by
  unfold SemanticOutcomes.textParseExpected
  rw [dite_eq_right hinvalid]

private theorem literalBranch_eq_iff (part : Slice Std.U8)
    (o : Option request.GatewayField) :
    literalBranch part = .ok o ↔ LiteralOutcome part.val o := by
  unfold literalBranch
  simp only [SemanticOutcomes.literal_part_eq_expected part, bind_ok]
  by_cases hacc : SemanticOutcomes.literalPartExpected part = true
  · have hAccepted : LiteralListAccepted part.val :=
      (literalPartExpected_eq_true_iff part).mp hacc
    simp only [hacc, ite_true]
    rw [SemanticOutcomes.text_parse_eq_expected part]
    simp only [bind_ok]
    by_cases hvalid : Utf8Valid part.val
    · rw [textParseExpected_ok part hvalid]
      dsimp only
      let path : alloc.vec.Vec request.GatewaySegment :=
        ⟨[request.GatewaySegment.Literal part], by
          show 1 < UScalarTy.Usize.size
          decide⟩
      have hpush : (alloc.vec.Vec.new request.GatewaySegment).push
          (request.GatewaySegment.Literal part) = Result.ok path :=
        alloc.vec.Vec.push_eq_ok_iff.mpr rfl
      simp only [hpush, bind_ok]
      rw [AuthzProof.textFrom]
      simp only [bind_ok]
      constructor
      · intro h
        rw [← Result.ok.inj h]
        left
        refine ⟨hAccepted, hvalid, _, part, rfl, rfl, ?_, rfl⟩
        simp [path]
      · intro hspec
        rcases hspec with ⟨_, _, f, lit, hf, hn, hp, hl⟩ |
          ⟨hnone, ho⟩
        · rw [hf]
          apply congrArg Result.ok
          apply congrArg some
          have hlit : lit = part := slice_eq_of_val_eq hl
          apply gatewayField_eq_of_val_eq
          · rw [hn]; rfl
          · rw [hp, hlit]
        · exact absurd ⟨hAccepted, hvalid⟩ hnone
    · rw [textParseExpected_err part hvalid]
      simp only
      constructor
      · intro h
        have ho : (none : Option request.GatewayField) = o := Result.ok.inj h
        subst ho
        right
        refine ⟨?_, rfl⟩
        intro hconj
        exact hvalid hconj.2
      · intro hspec
        rcases hspec with ⟨_, hval, _, _, _, _, _, _⟩ | ⟨_, ho⟩
        · exact absurd hval hvalid
        · rw [ho]
  · have hbf : SemanticOutcomes.literalPartExpected part = false := by
      cases h : SemanticOutcomes.literalPartExpected part with
      | false => rfl
      | true => exact absurd h hacc
    have hNotAcc : ¬ LiteralListAccepted part.val := by
      intro h
      exact hacc ((literalPartExpected_eq_true_iff part).mpr h)
    simp only [hbf, Bool.false_eq_true, ite_false]
    constructor
    · intro h
      have ho : (none : Option request.GatewayField) = o := Result.ok.inj h
      subst ho
      right
      refine ⟨?_, rfl⟩
      intro hconj
      exact hNotAcc hconj.1
    · intro hspec
      rcases hspec with ⟨hac, _, _, _, _, _, _, _⟩ | ⟨_, ho⟩
      · exact absurd hac hNotAcc
      · rw [ho]

theorem parse_gateway_template_part_literal_iff
    (stem : Slice Std.U8) (start finish : Std.Usize)
    (o : Option request.GatewayField)
    (hstartLt : start.val < finish.val)
    (hfinish : finish.val ≤ stem.val.length)
    (_hcap : 2 * stem.val.length + 2 < UScalarTy.Usize.size)
    (first : Std.U8) (rest : List Std.U8)
    (hpartList : PartList stem start finish = first :: rest)
    (hfirst : first.val ≠ 123) :
    request.parse_gateway_template_part stem start finish = .ok o ↔
      LiteralOutcome (PartList stem start finish) o := by
  have hstart : start.val ≤ finish.val := Nat.le_of_lt hstartLt
  obtain ⟨left, tail, part, restSlice, off, hsplit1, hsub, hsplit2, _, hpartEq⟩ :=
    part_eq_PartList stem start finish hstart hfinish
  have hpartVal : part.val = first :: rest := by
    rw [hpartEq, hpartList]
  have hpos : 0 < part.val.length := by
    rw [hpartVal]; simp
  have hidx : Slice.index_usize part (⟨0, by decide⟩ : Std.Usize) = .ok first := by
    have h := Slice.index_usize_of_lt part (⟨0, by decide⟩ : Std.Usize) hpos
    simpa [hpartVal] using h
  have hneqStart : finish ≠ start := by
    intro h
    have hv : finish.val = start.val := congrArg UScalar.val h
    omega
  have hfirstNe : first ≠ (⟨123, by decide⟩ : Std.U8) := by
    intro h
    exact hfirst (congrArg UScalar.val h)
  rw [← hpartEq]
  unfold request.parse_gateway_template_part
  rw [ite_eq_right hneqStart]
  simp only [hsplit1, bind_ok, hsub, hsplit2]
  simp only [hidx, bind_ok]
  rw [ite_eq_right hfirstNe]
  change literalBranch part = .ok o ↔ LiteralOutcome part.val o
  exact literalBranch_eq_iff part o

end AuthzProof.GatewayTemplateLiteral
