module
public import AuthzProof.GatewaySchemaComplete
public import AuthzProof.GatewaySchemaParseFull
public import AuthzProof.GatewaySchemaParseFinal
public import AuthzProof.GatewaySchemaParseExact
public import AuthzProof.GatewayTemplateExact
public import AuthzProof.GatewayTemplateProof

/-! Exact template-part parsing: closed empty-range case. -/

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
namespace AuthzProof.GatewayTemplateMain

theorem parse_gateway_template_part_eq_iff_of_finish_eq_start
    (stem : Slice Std.U8) (start : Std.Usize)
    (o : Option request.GatewayField) :
    request.parse_gateway_template_part stem start start = .ok o ↔
      TemplatePartSpec stem start start o := by
  have hparse : request.parse_gateway_template_part stem start start = .ok none := by
    unfold request.parse_gateway_template_part
    simp
  rw [hparse]
  constructor
  · intro h
    have ho : (none : Option request.GatewayField) = o := Result.ok.inj h
    subst ho
    unfold TemplatePartSpec
    left
    exact ⟨rfl, rfl⟩
  · intro h
    unfold TemplatePartSpec at h
    rcases h with ⟨_, ho⟩ | ⟨hlt, _⟩
    · rw [ho]
    · omega

theorem parse_gateway_template_part_finish_eq_start_exact
    (stem : Slice Std.U8) (start : Std.Usize) :
    request.parse_gateway_template_part stem start start = .ok none ∧
      TemplatePartSpec stem start start none := by
  have hiff := parse_gateway_template_part_eq_iff_of_finish_eq_start stem start none
  have hspec : TemplatePartSpec stem start start none := by
    unfold TemplatePartSpec
    left
    exact ⟨rfl, rfl⟩
  exact ⟨hiff.mpr hspec, hspec⟩

end AuthzProof.GatewayTemplateMain
