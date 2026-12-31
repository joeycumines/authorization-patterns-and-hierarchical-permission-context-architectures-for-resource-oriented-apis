module
public import AuthzProof.ExtensionRole
public import AuthzProof.Annotators

/-! The reference and private option families share one grammar. A Core
reader may omit the guard, never the method or service declaration.
Errors are those of §4.2 registration, not request-time denials. -/
@[expose] public section
open Aeneas.Bounded authz descriptor
namespace AuthzProof.SchemaRules
open Gives

def GuardRole (s : Schema) : Ans Unit → Prop :=
  if s.core_client then Ok () else
  match s.tags.field with
  | none => Ok ()
  | some n =>
    Then (OptionRole s pb%"field" n pb%"google.protobuf.FieldOptions" pb%"FieldAuthz" true)
      fun present => if present then GuardLayout s else Ok ()

def Conforms (s : Schema) : Ans Unit → Prop :=
  Then (Required (s.extension_package.bytes.val ≠ [])) fun _ =>
  Then (OptionRole s pb%"method" s.tags.method methodOptions pb%"MethodAuthz" false) fun _ =>
  Then (OptionRole s pb%"service" s.tags.service pb%"google.protobuf.ServiceOptions" pb%"ServiceAuthz" false) fun _ =>
  Then (MethodLayout s) fun _ =>
  Then (Layout s pb%"ServiceAuthz" (Arity 3)) fun svc =>
  Then (Required (PayloadMember s svc (tag 1) pb%"api_service" (Kind 9) false pb%"" pb%"")) fun _ =>
  Then (Required (PayloadMember s svc (tag 2) pb%"required" (Kind 8) false pb%"" pb%"")) fun _ =>
  Then (Required (PayloadMember s svc (tag 3) pb%"imported_methods" (Kind 11) true pb%"ImportedMethod" pb%"")) fun _ =>
  Then (Layout s pb%"ImportedMethod" (Arity 4)) fun i =>
  Then (Required (PayloadMember s i (tag 1) pb%"method" (Kind 9) false pb%"" pb%"")) fun _ =>
  Then (Required (PayloadMember s i (tag 2) pb%"authz" (Kind 11) false pb%"MethodAuthz" pb%"")) fun _ =>
  Then (Required (PayloadMember s i (tag 3) pb%"no_side_effects" (Kind 8) false pb%"" pb%"")) fun _ =>
  Then (Required (PayloadMember s i (tag 4) pb%"unimplemented" (Kind 8) false pb%"" pb%"")) fun _ =>
  GuardRole s

macro "role_layout " linked:ident fits:ident : tactic => `(tactic| (
  refine tries (role_gives $linked $fits _ _ _ _ _ ?_ ?_) (fun _ _ => ?_) (fun _ => ⟨_,rfl,rfl⟩)
  · unfold DescriptorSize.Short; decide
  · unfold DescriptorSize.Short; decide))

set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

theorem family_gives {s : Schema} (linked : Linked s) (fits : FitsPackage s) :
    Gives Eq (extensions.Schema.check_extensions s) (Conforms s) := by
  unfold extensions.Schema.check_extensions Conforms
  refine known (textIsEmpty _) (tries (require_known (by simp)) (fun _ _ => ?_) (fun _ => ⟨_,rfl,rfl⟩))
  role_layout linked fits
  role_layout linked fits
  refine tries (method_layout linked fits) (fun _ _ => ?_) (fun _ => ⟨_,rfl,rfl⟩)
  record_layout fits svc hsvc
  iterate 3 member_layout linked fits hsvc
  record_layout fits i hi
  iterate 4 member_layout linked fits hi
  unfold GuardRole
  by_cases core : s.core_client = true
  · simp only [core,ite_true]
    exact is_ok rfl
  simp only [ite_eq_right core]
  cases s.tags.field with
  | none => exact is_ok rfl
  | some n =>
    refine tries (role_gives linked fits _ _ _ _ _ ?_ ?_) (fun present _ => ?_) (fun _ => ⟨_,rfl,rfl⟩)
    · unfold DescriptorSize.Short; decide
    · unfold DescriptorSize.Short; decide
    cases present <;> simp only [ite_true,Bool.false_eq_true,ite_false]
    · exact is_ok rfl
    · rw [← then_self (GuardLayout s)]
      exact tries (guard_layout linked fits) (fun u _ => by cases u; exact is_ok rfl) (fun _ => ⟨_,rfl,rfl⟩)

def Configured (bytes : Slice Std.U8) (service : Str) (tags : extensions.AuthzExtensions)
    (coreClient : Bool) : Ans (Schema × Std.Usize) → Prop :=
  Then (Located bytes service tags coreClient) fun (s,i) => Then (Conforms s) fun _ => Annotated s fun s => Ok (s,i)

theorem configured_facts {bytes service tags coreClient s i}
    (config : Configured bytes service tags coreClient (.Ok (s,i))) :
    Ready s ∧ i.val < s.services.val.length ∧ s.services.val[i.val]?.map (·.name) = some service ∧
      FitsPackage s ∧ Conforms s (.Ok ()) := by
  obtain ⟨⟨_,_⟩,loc,h⟩ := Then.ok config
  obtain ⟨u,conforms,a,ready,eq⟩ := Then.ok h
  cases eq
  obtain ⟨_,inside,name,fit⟩ := located_facts loc
  exact ⟨ready,inside,name,fit,conforms⟩

theorem read_configured (bytes service tags advisory coreClient) :
    PrefixOf (register.Catalog.read bytes service tags advisory coreClient)
      (Configured bytes service tags coreClient) := by
  unfold register.Catalog.read Configured Located
  rw [then_then]
  refine prefix_then (decode_gives bytes tags) (fun s decl => ?_) (fun _ => rfl)
  have linked := declared_linked decl
  obtain ⟨i,hi,spec⟩ := CatalogInterpret.service_index_meaning s service
  simp only [alloc.string.String.from_str, alloc.string.String.deref, alloc.string.String.as_str, bind_ok, hi]
  have unique : ∀ j, CatalogInterpret.ServiceIndexMeaning s service j ↔ j = i :=
    fun j => ⟨fun h => selection_unique h spec, fun h => h.symm ▸ spec⟩
  conv => arg 2; simp only [unique,exists_eq_left]
  cases i with
  | none =>
    rw [then_refuse]
    exact ⟨.Err .MissingService,fun _ => Iff.rfl,fun _ h => by cases h; rfl⟩
  | some j =>
    have owner : Gives Eq (extensions.Schema.annotation_package {s with core_client := coreClient})
        (Owner s s.extensions.val) := owner_gives (s := s) linked
    dsimp only
    rw [then_then, configured _ _ fun _ _ => rfl]
    refine prefix_then owner (fun p h => ?_) (fun _ => rfl)
    rw [then_ok']
    refine prefix_then (family_gives (configure_linked linked p coreClient s.annotators) (owner_size linked h))
      (fun _ _ => ?_) (fun _ => rfl)
    obtain ⟨a,_,_,same⟩ := annotated_known (configure_linked linked p coreClient s.annotators) (owner_size linked h)
    rw [same]
    exact ⟨_,fun _ => Iff.rfl,fun _ h => by cases h⟩

#print axioms family_gives
#print axioms read_configured
end AuthzProof.SchemaRules
