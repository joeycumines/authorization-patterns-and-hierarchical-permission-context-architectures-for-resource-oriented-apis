module
public import AuthzProof.OptionMember
public import AuthzProof.Literals

/-! The v1.8 declaration grammar. Each record has the stated arity and
each field has its wire number, kind, repetition, referenced type and
oneof. Use unqualified names here: `Layout` and `Variant` qualify them
in the package selected from the descriptor set. -/
@[expose] public section
open Aeneas.Bounded authz descriptor
namespace AuthzProof.SchemaRules
open Gives

abbrev Arity (n : Nat) (h : n < UScalarTy.Usize.size := by decide) : Std.Usize := ⟨n,h⟩
abbrev Kind (n : Nat) (h : n < UScalarTy.U8.size := by decide) : Std.U8 := ⟨n,h⟩
abbrev Discriminant (n : Int) (h : -IScalarTy.I32.half ≤ n ∧ n < IScalarTy.I32.half := by decide) :
    Std.I32 := ⟨n,h⟩

def MethodLayout (s : Schema) : Ans Unit → Prop :=
  Then (Layout s pb%"MethodAuthz" (Arity 5)) fun m =>
  Then (Required (PayloadMember s m (tag 1) pb%"standard" (Kind 11) false pb%"Standard" pb%"form")) fun _ =>
  Then (Required (PayloadMember s m (tag 2) pb%"handler_policy" (Kind 9) false pb%"" pb%"form")) fun _ =>
  Then (Required (PayloadMember s m (tag 3) pb%"requirements" (Kind 11) true pb%"Requirement" pb%"")) fun _ =>
  Then (Required (PayloadMember s m (tag 4) pb%"item_filter" (Kind 9) false pb%"" pb%"")) fun _ =>
  Then (Required (PayloadMember s m (tag 5) pb%"partial_success" (Kind 14) false pb%"MethodAuthz.PartialSuccess" pb%"")) fun _ =>
  Then (Variant s pb%"MethodAuthz.PartialSuccess" (Discriminant 0) pb%"PARTIAL_SUCCESS_UNSPECIFIED") fun _ =>
  Then (Variant s pb%"MethodAuthz.PartialSuccess" (Discriminant 1) pb%"NEVER") fun _ =>
  Then (Variant s pb%"MethodAuthz.PartialSuccess" (Discriminant 2) pb%"ALWAYS") fun _ =>
  Then (Variant s pb%"MethodAuthz.PartialSuccess" (Discriminant 3) pb%"REQUEST_SELECTED") fun _ =>
  Then (Layout s pb%"Standard" (Arity 1)) fun std =>
  Then (Required (PayloadMember s std (tag 1) pb%"wildcard_variables" (Kind 9) true pb%"" pb%"")) fun _ =>
  Then (Layout s pb%"Requirement" (Arity 9)) fun r =>
  Then (Required (PayloadMember s r (tag 1) pb%"access_class" (Kind 14) false pb%"Requirement.AccessClass" pb%"")) fun _ =>
  Then (Required (PayloadMember s r (tag 2) pb%"operation" (Kind 9) false pb%"" pb%"")) fun _ =>
  Then (Required (PayloadMember s r (tag 3) pb%"target_field" (Kind 9) false pb%"" pb%"target")) fun _ =>
  Then (Required (PayloadMember s r (tag 4) pb%"service_root" (Kind 11) false pb%"ServiceRoot" pb%"target")) fun _ =>
  Then (Layout s pb%"ServiceRoot" (Arity 0)) fun _ =>
  Then (Required (PayloadMember s r (tag 5) pb%"resource_type" (Kind 9) false pb%"" pb%"")) fun _ =>
  Then (Required (PayloadMember s r (tag 6) pb%"condition" (Kind 9) false pb%"" pb%"")) fun _ =>
  Then (Required (PayloadMember s r (tag 7) pb%"explicit_grant_only" (Kind 8) false pb%"" pb%"")) fun _ =>
  Then (Required (PayloadMember s r (tag 8) pb%"wildcard_variables" (Kind 9) true pb%"" pb%"")) fun _ =>
  Then (Required (PayloadMember s r (tag 9) pb%"parent_target" (Kind 8) false pb%"" pb%"")) fun _ =>
  Then (Variant s pb%"Requirement.AccessClass" (Discriminant 0) pb%"ACCESS_CLASS_UNSPECIFIED") fun _ =>
  Then (Variant s pb%"Requirement.AccessClass" (Discriminant 1) pb%"READ") fun _ =>
  Then (Variant s pb%"Requirement.AccessClass" (Discriminant 2) pb%"CREATE") fun _ =>
  Then (Variant s pb%"Requirement.AccessClass" (Discriminant 3) pb%"UPDATE") fun _ =>
  Then (Variant s pb%"Requirement.AccessClass" (Discriminant 4) pb%"DELETE") fun _ =>
  Then (Variant s pb%"Requirement.AccessClass" (Discriminant 5) pb%"ADMIN") fun _ =>
  Variant s pb%"Requirement.AccessClass" (Discriminant 6) pb%"EXECUTE"

def GuardLayout (s : Schema) : Ans Unit → Prop :=
  Then (Layout s pb%"FieldAuthz" (Arity 3)) fun g =>
  Then (Required (PayloadMember s g (tag 1) pb%"access_class" (Kind 14) false pb%"FieldAuthz.AccessClass" pb%"")) fun _ =>
  Then (Required (PayloadMember s g (tag 2) pb%"operation" (Kind 9) false pb%"" pb%"")) fun _ =>
  Then (Required (PayloadMember s g (tag 3) pb%"explicit_grant_only" (Kind 8) false pb%"" pb%"")) fun _ =>
  Then (Variant s pb%"FieldAuthz.AccessClass" (Discriminant 0) pb%"ACCESS_CLASS_UNSPECIFIED") fun _ =>
  Then (Variant s pb%"FieldAuthz.AccessClass" (Discriminant 1) pb%"UPDATE") fun _ =>
  Variant s pb%"FieldAuthz.AccessClass" (Discriminant 2) pb%"ADMIN"

macro "record_layout " fits:ident m:ident hm:ident : tactic => `(tactic| (
  refine tries (layout_gives $fits _ ?_ _) (fun $m $hm => ?_) (fun _ => ⟨_,rfl,rfl⟩)
  · unfold DescriptorSize.Short; decide))

macro "member_layout " linked:ident fits:ident hm:ident : tactic => `(tactic| (
  refine tries (member_gives $linked $fits _ (layout_mem $hm) _ _ _ _ _ _ ?_)
    (fun _ _ => ?_) (fun _ => ⟨_,rfl,rfl⟩)
  · unfold DescriptorSize.Short; decide))

macro "enum_layout " fits:ident : tactic => `(tactic| (
  first
  | (refine tries (variant_exact $fits _ ?_ _ _) (fun _ _ => ?_) (fun _ => ⟨_,rfl,rfl⟩)
     · unfold DescriptorSize.Short; decide)
  | (refine variant_exact $fits _ ?_ _ _
     unfold DescriptorSize.Short; decide)))

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem guard_layout {s : Schema} (linked : Linked s) (fits : FitsPackage s) :
    Gives Eq (extensions.Schema.guard_payload s) (GuardLayout s) := by
  unfold extensions.Schema.guard_payload GuardLayout
  record_layout fits g hg
  iterate 3 member_layout linked fits hg
  iterate 3 enum_layout fits

theorem method_layout {s : Schema} (linked : Linked s) (fits : FitsPackage s) :
    Gives Eq (extensions.Schema.method_payload s) (MethodLayout s) := by
  unfold extensions.Schema.method_payload MethodLayout
  record_layout fits m hm
  iterate 5 member_layout linked fits hm
  iterate 4 enum_layout fits
  record_layout fits std hstd
  member_layout linked fits hstd
  record_layout fits r hr
  iterate 4 member_layout linked fits hr
  record_layout fits root hroot
  iterate 5 member_layout linked fits hr
  iterate 7 enum_layout fits

#print axioms guard_layout
#print axioms method_layout
end AuthzProof.SchemaRules
