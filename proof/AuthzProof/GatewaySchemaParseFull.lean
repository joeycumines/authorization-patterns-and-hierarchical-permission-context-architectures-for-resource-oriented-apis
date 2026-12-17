module
public import AuthzProof.GatewaySchemaComplete
public import AuthzProof.GatewaySchemaParseExact

/-! Deterministic exact semantic outcomes for the gateway parsing helpers. -/

@[expose] public section
open Aeneas.Bounded authz
open AuthzProof.GatewaySchemaFull
open AuthzProof.GatewaySchemaTotal
open AuthzProof.GatewaySchemaComplete
open AuthzProof.GatewaySchemaParseExact
namespace AuthzProof.GatewaySchemaParseFull

namespace SemanticOutcomes

private theorem slice_eq_of_val_eq {α : Type} {a b : Slice α}
    (h : a.val = b.val) : a = b := by
  cases a with | mk av ah =>
  cases b with | mk bv bh =>
  simp only [Slice.mk.injEq]
  exact h

noncomputable def textParseExpected (part : Slice Std.U8) :
    core.result.Result name.Text name.NameError := by
  classical
  exact if h : Utf8Valid part.val then .Ok part else .Err .InvalidUtf8

theorem text_parse_eq_expected (part : Slice Std.U8) :
    name.Text.parse part = .ok (textParseExpected part) := by
  rcases AuthzProof.Utf8.parse_total part with ⟨valid, hparse⟩ | ⟨invalid, hparse⟩
  · unfold textParseExpected
    rw [dite_eq_left valid]
    exact hparse
  · unfold textParseExpected
    rw [dite_eq_right invalid]
    exact hparse

noncomputable def literalPartExpected (part : Slice Std.U8) : Bool := by
  classical
  exact if h : LiteralPart.Accepted part then true else false

theorem literal_part_eq_expected (part : Slice Std.U8) :
    request.literal_part part = .ok (literalPartExpected part) := by
  obtain ⟨b, hparse, hspec⟩ := LiteralPart.literal_part_total_and_exact part
  have hb : b = literalPartExpected part := by
    unfold literalPartExpected
    by_cases hacc : LiteralPart.Accepted part
    · have hbtrue : b = true := hspec.mpr hacc
      rw [hbtrue]
      rw [dite_eq_left hacc]
    · have hbfalse : b = false := by
        cases b with
        | false => rfl
        | true => exact absurd (hspec.mp rfl) hacc
      rw [hbfalse]
      rw [dite_eq_right hacc]
  rw [← hb]
  exact hparse

noncomputable def dottedPathExpected (part : Slice Std.U8) : Bool := by
  classical
  exact if h : DottedPathFull.GoodSegments (DottedPathFull.SplitDots part.val) false
    then true else false

theorem dotted_path_eq_expected (part : Slice Std.U8)
    (hfits : part.val.length + 1 < UScalarTy.Usize.size) :
    request.dotted_path part = .ok (dottedPathExpected part) := by
  obtain ⟨b, hparse, hspec⟩ :=
    DottedPathFull.dotted_path_total_and_exact part hfits
  have hb : b = dottedPathExpected part := by
    unfold dottedPathExpected
    by_cases hgood : DottedPathFull.GoodSegments (DottedPathFull.SplitDots part.val) false
    · have hbtrue : b = true := hspec.mpr hgood
      rw [hbtrue]
      rw [dite_eq_left hgood]
    · have hbfalse : b = false := by
        cases b with
        | false => rfl
        | true => exact absurd (hspec.mp rfl) hgood
      rw [hbfalse]
      rw [dite_eq_right hgood]
  rw [← hb]
  exact hparse

theorem snake_spec_unique {bytes : Slice Std.U8} {a b : name.Text}
    (ha : SnakeFull.SnakeResultSpec bytes a)
    (hb : SnakeFull.SnakeResultSpec bytes b) : a = b := by
  rcases ha with ⟨hav, havVal⟩ | ⟨hna, havVal⟩
  · rcases hb with ⟨hbv, hbvVal⟩ | ⟨hnb, _⟩
    · exact slice_eq_of_val_eq (havVal.trans hbvVal.symm)
    · exact absurd hav hnb
  · rcases hb with ⟨hbv, _⟩ | ⟨_, hbvVal⟩
    · exact absurd hbv hna
    · exact slice_eq_of_val_eq (havVal.trans hbvVal.symm)

noncomputable def pathExpected (raw : Slice Std.U8) :
    Option (alloc.vec.Vec request.GatewaySegment) := by
  classical
  exact if h : ∃ o, PathExact.GatewayPathSpec raw o then Classical.choose h else none

theorem parse_gateway_path_eq_expected (raw : Slice Std.U8)
    (hfits : raw.val.length + 1 < UScalarTy.Usize.size) :
    request.parse_gateway_path raw = .ok (pathExpected raw) := by
  obtain ⟨o, hparse, hspec⟩ :=
    PathExact.parse_gateway_path_total_and_exact raw hfits
  have hex : ∃ o, PathExact.GatewayPathSpec raw o := ⟨o, hspec⟩
  have hchooseSpec : PathExact.GatewayPathSpec raw (Classical.choose hex) :=
    Classical.choose_spec hex
  have heq : pathExpected raw = o := by
    unfold pathExpected
    rw [dite_eq_left hex]
    exact PathExact.GatewayPathSpec_unique raw hchooseSpec hspec
  rw [hparse, heq]

end SemanticOutcomes

end AuthzProof.GatewaySchemaParseFull
