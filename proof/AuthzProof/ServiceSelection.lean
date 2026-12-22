module
public import AuthzProof.CollectReads
public import AuthzProof.ServiceIndex

@[expose] public section
open Aeneas.Bounded authz

namespace AuthzProof.SchemaRules
open Gives

/-- The selected service and its declarations before sibling services are combined. -/
structure Selection where
  schema : Schema
  index : Std.Usize
  package : Str
  options : ServiceOptions
  resources : Vec Resource
  logical : Option Str

def Selects (bytes : Slice Std.U8) (service : Str) (tags : descriptor.extensions.AuthzExtensions) (lite : Bool) :
    Ans Selection → Prop :=
  Then (Configured bytes service tags lite) fun (s,j) o =>
    ∃ v, s.services.val[j.val]? = some v ∧
        Within s v.file (fun f =>
          Then (ServiceDeclares s v) fun opts =>
          Then (LocalResources s f.package) fun rs =>
          Then (AuthzProof.Service.ApiNameResult rs.val opts.api) fun logical =>
          Ok ⟨s, j, f.package, opts, rs, logical⟩) o

set_option maxRecDepth 4096 in
theorem interpret_selection (bytes : Slice Std.U8) (service : Str) (tags advisory lite) :
    PrefixOf (descriptor.register.Catalog.read bytes service tags advisory lite) (Selects bytes service tags lite) := by
  unfold descriptor.register.Catalog.read Selects Configured Located
  simp only [then_then]
  refine prefix_then (decode_gives bytes tags) (fun raw hs => ?_) (fun _ => rfl)
  have initial := declared_linked hs
  obtain ⟨i, hi, spec⟩ := CatalogInterpret.service_index_meaning raw service
  simp only [alloc.string.String.from_str, bind_ok, hi]
  have uniq : ∀ j, CatalogInterpret.ServiceIndexMeaning raw service j ↔ j = i :=
    fun j => ⟨fun h => selection_unique h spec, fun h => h.symm ▸ spec⟩
  conv => arg 2; simp only [uniq, exists_eq_left]
  cases i
  case none =>
    simp only [then_refuse]
    exact ⟨.Err .MissingService, fun _ => Iff.rfl, fun _ h => by cases h; rfl⟩
  rename_i j
  simp only [then_then]
  have resolving : Gives Eq (descriptor.extensions.Schema.annotation_package {raw with core_client := lite})
      (Owner raw raw.extensions.val) := owner_gives (s := raw) initial
  refine prefix_then resolving (fun package hpkg => ?_) (fun _ => rfl)
  let s : Schema := {raw with extension_package := package, core_client := lite}
  have linked : Linked s := configure_linked initial package lite
  have fits : FitsPackage s := owner_size initial hpkg
  simp only [then_ok']
  refine prefix_then (family_gives linked fits) (fun _ conforms => ?_) (fun _ => rfl)
  obtain ⟨lt, _, _⟩ := spec
  have here := List.getElem?_eq_getElem lt
  have placed := initial.placed.services _ (List.getElem_mem lt)
  have file := List.getElem?_eq_getElem placed
  simp only [index_known here, index_known file, bind_ok, textClone]
  conv => arg 2; simp only [then_ok', Within, here, file, Option.some.injEq, exists_eq_left', then_then]
  refine prefix_then (service_options_give linked fits placed) (fun opts decl => ?_) (fun _ => rfl)
  refine prefix_then (local_gives' linked _) (fun rs loc => ?_) (fun _ => rfl)
  refine prefix_then (of_iff (AuthzProof.Service.api_name_total _ _) (AuthzProof.Service.api_name _ _)) (fun logical _ => ?_) (fun _ => rfl)
  exact ⟨_, fun _ => Iff.rfl, fun _ h => by cases h⟩

#print axioms interpret_selection
end AuthzProof.SchemaRules
