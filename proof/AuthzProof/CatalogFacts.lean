module
public import AuthzProof.InterpretReads
public import AuthzProof.DeclaredMethods

/-! §§4.2, 4.5. Successful interpretation establishes these invariants
    for downstream users without replaying registration. They hold for
    the advisory interpreter as well as the strict server. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives

structure CatalogFacts (c : descriptor.Catalog) : Prop where
  schema : MethodInputs c.schema
  logical : ApiRoom c.service
  resources : SizedList c.resources
  count : c.methods.val.length ≤ 2 * 16777216
  methods : ∀ m ∈ c.methods.val, SmallMethod m
  stated : ∀ m ∈ c.methods.val, Stated m
  keys : CollectedKeys c.methods (.Ok c.keys)
  filters : ∃ available, FiltersValid available c.methods c.keys
  guards : ∃ available guards, ValidGuards c.schema available (.Ok ()) ∧
    Definitions (WriterShape c.schema) available (.Ok guards) ∧ GuardsAgree guards c.keys

/-- The catalog's names are in its tables, so a lookup finds what the schema declares. -/
theorem CatalogFacts.indexed {c : descriptor.Catalog} (h : CatalogFacts c) : NameTables.Indexed c.schema := h.schema.linked.indexed

private theorem reference_sizes {available reserved own xs out}
    (sizes : SizedList available) (start : SizedList own)
    (read : Goes (Reference available reserved) Ok own xs (.Ok out)) : SizedList out := by
  refine Goes.keeps (fun _ v => SizedList v) (fun _ _ _ _ prior step => ?_) start read
  rcases step with ⟨_,same⟩ | ⟨_,_ | r,lookup,step⟩
  · cases same;exact prior
  · cases step
  rcases step with ⟨_,same⟩ | ⟨_,⟨_,bad⟩ | ⟨_,step⟩⟩
  · cases same;exact prior
  · cases bad
  obtain ⟨_,_,_,eq,same⟩ := Then.ok step
  cases same
  intro x mem
  rw [eq] at mem
  rcases List.mem_append.mp mem with old | last
  · exact prior x old
  cases List.mem_singleton.mp last
  rw [Scan.Lookup] at lookup
  exact sizes r lookup.mem

private theorem config_source {bytes service tags lite s i}
    (config : Configured bytes service tags lite (.Ok (s,i))) :
    ∃ raw package a, Declares bytes tags (.Ok raw) ∧
      s = {raw with extension_package := package,core_client := lite,annotators := a} := by
  obtain ⟨⟨_,_⟩,loc,rest⟩ := Then.ok config
  obtain ⟨_,_,a,_,eq⟩ := Then.ok rest
  cases eq
  obtain ⟨raw,decl,_ | _,_,loc⟩ := Then.ok loc
  · cases loc
  obtain ⟨package,_,same⟩ := Then.ok loc
  cases same;exact ⟨raw,package,a,decl,rfl⟩

private theorem roster_source {p ms own available advisory methods}
    (roster : MethodRoster MethodReaders p ms own available advisory (.Ok methods)) :
    ∃ b locals entries, MethodsOf p.schema ms advisory (MethodReaders p.schema available p.logical)
      (.Ok (b,locals,entries)) ∧
      Resolve p.schema (ReadImportsWith MethodReaders p own available) advisory locals entries (.Ok methods) := by
  obtain ⟨⟨b,locals,entries⟩,read,imports⟩ := Then.ok roster
  refine ⟨b,locals,entries,read,?_⟩
  simp only [ImportedRoster] at imports
  obtain ⟨_,_,_,_,h⟩ := Then.ok imports
  have done {xs} (served : Served p xs (.Ok methods)) : methods = xs := by
    rcases served with ⟨_,⟨_,eq⟩ | ⟨_,bad⟩⟩ | ⟨_,eq⟩
    · cases eq;rfl
    · cases bad
    cases eq;rfl
  rcases h with ⟨_,h⟩ | ⟨_,h⟩
  · obtain ⟨_,_,h⟩ := Then.ok h
    obtain ⟨_,read,served⟩ := Then.ok h
    rw [done served];exact read
  obtain ⟨_,read,served⟩ := Then.ok h
  rw [done served];exact read

private theorem guarded_source {bytes service tags lite p ms own available}
    (h : Guarded bytes service tags lite (.Ok (p,ms,own,available))) :
    (∃ raw package a, Declares bytes tags (.Ok raw) ∧
      p.schema = {raw with extension_package := package,core_client := lite,annotators := a}) ∧
    LocalResources p.schema p.package (.Ok p.resources) ∧
    AuthzProof.Service.ApiNameResult p.resources.val p.options.api (.Ok p.logical) ∧
    ReadyForMethods p ms own available ∧ ValidGuards p.schema available (.Ok ()) := by
  obtain ⟨⟨_,_,_,_⟩,supply,h⟩ := Then.ok h
  obtain ⟨⟨⟩,guards,same⟩ := Then.ok h
  cases same
  obtain ⟨⟨_,_,_⟩,combine,supply⟩ := Then.ok supply
  obtain ⟨_,resources,same⟩ := Then.ok supply
  cases same
  obtain ⟨⟨_,_⟩,collect,combine⟩ := Then.ok combine
  obtain ⟨_,merged,same⟩ := Then.ok combine
  cases same
  obtain ⟨_,selected,collect⟩ := Then.ok collect
  obtain ⟨_,members,same⟩ := Then.ok collect
  cases same
  obtain ⟨⟨s,i⟩,config,svc,here,f,_,decls⟩ := Then.ok selected
  obtain ⟨opts,decl,decls⟩ := Then.ok decls
  obtain ⟨rs,loc,decls⟩ := Then.ok decls
  obtain ⟨api,name,eq⟩ := Then.ok decls
  cases eq
  obtain ⟨linked,_,_,fit,_⟩ := configured_facts config
  obtain ⟨count,facts⟩ := members_limits (p := ⟨s,i,f.package,opts,rs,api⟩) here decl loc members
  exact ⟨config_source config,loc,name,⟨linked,fit,members,count,facts,merged,resources⟩,guards⟩

theorem catalog_facts {bytes service tags advisory lite c}
    (read : CatalogMeaning MethodReaders bytes service tags advisory lite (.Ok c)) :
    c.selected = service ∧ c.schema.tags = tags ∧ c.schema.core_client = lite ∧ CatalogFacts c := by
  obtain ⟨⟨p,own,available,methods⟩,interpret,final⟩ := Then.ok read
  obtain ⟨⟨_,ms,_,_⟩,guarded,interpret⟩ := Then.ok interpret
  obtain ⟨_,roster,eq⟩ := Then.ok interpret
  cases eq
  obtain ⟨⟨raw,package,a,decl,config⟩,loc,name,ready,guards⟩ := guarded_source guarded
  obtain ⟨b,locals,entries,localRead,resolved⟩ := roster_source roster
  have small := (readers_complete bytes tags advisory lite).method_sizes raw decl package a p ms own
    available config loc name ready guards b locals entries localRead methods resolved
  have stated := all_methods (fun _ => unknown_stated) localRead resolved (fun _ _ _ _ _ _ _ _ _ _ => local_method_stated)
    (fun _ _ _ => imported_method_stated)
  have sources := member_sources loc ready.members
  have count := methods_limit decl (p := p) (by rw [config]) sources ready.entries localRead resolved
  have prior := combined_sizes sources ready.combined
  have all := available_sizes ready.linked prior ready.references
  obtain ⟨_,keys,final⟩ := Then.ok final
  obtain ⟨_,⟨filters,_⟩ | ⟨_,bad⟩,final⟩ := Then.ok final
  case inr => cases bad
  obtain ⟨_,refs,final⟩ := Then.ok final
  obtain ⟨_,_,_,_,refs⟩ := Then.ok refs
  obtain ⟨_,defs,final⟩ := Then.ok final
  obtain ⟨_,⟨agree,_⟩ | ⟨_,bad⟩,eq⟩ := Then.ok final
  case inr => cases bad
  cases eq
  refine ⟨rfl,?_,?_,method_inputs decl package lite a config ready.linked ready.fits,
    api_short loc name,reference_sizes all prior refs,count,small,stated,keys,⟨available,filters⟩,available,_,guards,defs,agree⟩
  · change p.schema.tags = tags;rw [config];exact (SchemaTotalBound.declared_budget decl).1
  · change p.schema.core_client = lite;rw [config]

/-- A catalog keeps the schema that its descriptor bytes declare. -/
theorem catalog_declared {bytes service tags advisory lite c}
    (read : CatalogMeaning MethodReaders bytes service tags advisory lite (.Ok c)) :
    ∃ raw package a, Declares bytes tags (.Ok raw) ∧ c.schema = {raw with extension_package := package,core_client := lite,annotators := a} := by
  obtain ⟨⟨p,own,available,methods⟩,interpret,final⟩ := Then.ok read
  obtain ⟨⟨_,ms,_,_⟩,guarded,interpret⟩ := Then.ok interpret
  obtain ⟨_,_,eq⟩ := Then.ok interpret
  cases eq
  obtain ⟨_,_,final⟩ := Then.ok final
  obtain ⟨_,_,final⟩ := Then.ok final
  obtain ⟨_,_,final⟩ := Then.ok final
  obtain ⟨_,_,final⟩ := Then.ok final
  obtain ⟨_,_,eq⟩ := Then.ok final
  cases eq
  exact (guarded_source guarded).1

#print axioms catalog_facts
#print axioms catalog_declared
end AuthzProof.SchemaRules
