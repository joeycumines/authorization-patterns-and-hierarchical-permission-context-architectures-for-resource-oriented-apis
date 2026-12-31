module
public import AuthzProof.InterpretReads
public import AuthzProof.DeclaredMethods

/-! §§4.2, 4.5. Successful interpretation establishes these invariants
    for downstream users without replaying registration. They hold for
    the advisory interpreter as well as the strict server. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives DescriptorSize

structure CatalogFacts (c : descriptor.Catalog) : Prop where
  schema : MethodInputs c.schema
  logical : ApiRoom c.service
  resources : SizedList c.resources
  types : NameTables.Named (·.resource_type) c.resources.val
  count : c.methods.val.length ≤ 2 * 16777216
  names : NameTables.Named (·.rpc) c.methods.val
  methods : ∀ m ∈ c.methods.val, SmallMethod m
  stated : ∀ m ∈ c.methods.val, Stated m
  keys : CollectedKeys c.methods (.Ok c.keys)
  filters : ∃ available, FiltersValid available c.methods c.keys
  guards : ∃ available guards, ValidGuards c.schema available (.Ok ()) ∧
    Definitions (WriterShape c.schema) available (.Ok guards) ∧ GuardsAgree guards c.keys

/-- The catalog's names are in its tables, so a lookup finds what the schema declares. -/
theorem CatalogFacts.indexed {c : descriptor.Catalog} (h : CatalogFacts c) : NameTables.Indexed c.schema := h.schema.linked.indexed

private theorem reference_sizes {available : KnownTypes} {reserved own xs out}
    (sizes : SizedList available.resources) (start : SizedList own)
    (read : Goes (Reference available reserved) Ok own xs (.Ok out)) : SizedList out := by
  refine Goes.keeps (fun _ v => SizedList v) (fun _ _ _ _ prior step => ?_) start read
  rcases step.ok with rfl | ⟨r,lookup,_,step⟩
  · exact prior
  obtain ⟨_,_,_,eq,same⟩ := step.ok
  cases same
  intro x mem
  rw [eq] at mem
  rcases List.mem_append.mp mem with old | last
  · exact prior x old
  cases List.mem_singleton.mp last
  exact sizes r (Scan.First.mem lookup)

theorem DistinctFrom.apart {r : Resource} {rs} (h : DistinctFrom r rs (.Ok ())) : ∀ q ∈ rs, q.resource_type ≠ r.resource_type := by
  induction rs with
  | nil => exact nofun
  | cons q rs ih =>
    cases h with
    | on step rest =>
      rcases step with ⟨_,bad⟩ | ⟨ne,_⟩
      · cases bad
      intro x mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact fun same => ne same.symm
      · exact ih rest x mem

/-- No two resources have the same type. -/
abbrev TypesApart (rs : Vec Resource) : Prop := (NameTables.spellings (·.resource_type) rs.val).Nodup

private theorem apart_push {rs out : Vec Resource} {r : Resource} (prior : TypesApart rs) (new : ∀ q ∈ rs.val, q.resource_type ≠ r.resource_type)
    (h : Adds rs r Ok (.Ok out)) : TypesApart out := by
  obtain ⟨_,eq,same⟩ := h
  cases same
  rw [TypesApart,eq,NameTables.spellings,List.map_append,List.nodup_append]
  refine ⟨prior,by simp,fun a ma b mb same => ?_⟩
  obtain ⟨q,mq,rfl⟩ := List.mem_map.mp ma
  cases List.mem_singleton.mp mb
  exact new q mq (NameParse.str_ext same)

theorem combined_apart {ms : Slice Member} {rs} (h : Combined ms (.Ok rs)) : TypesApart rs := by
  obtain ⟨_,good,same⟩ := Goes.through h (fun s => TypesApart s.1) (by simp [TypesApart]) fun m _ v w prior step => by
    rcases step with ⟨_,same⟩ | ⟨_,_,_,step⟩
    · cases same; exact prior
    obtain ⟨_,added,same⟩ := Then.ok step
    cases same
    obtain ⟨_,good,same⟩ := Goes.through added TypesApart prior fun r _ v w prior step => apart_push prior step.ok.2.1.apart step.ok.2.2
    cases same; exact good
  cases same; exact good

private theorem referenced_apart {available : KnownTypes} {reserved own xs out} (prior : TypesApart own)
    (h : Goes (Reference available reserved) Ok own xs (.Ok out)) : TypesApart out := by
  obtain ⟨_,good,same⟩ := Goes.through h TypesApart prior fun x _ v w prior step => by
    rcases step.ok with rfl | ⟨r,_,new,step⟩
    · exact prior
    exact apart_push prior new step.ok.2.2
  cases same; exact good

private theorem referenced_count {available : KnownTypes} {reserved own xs out}
    (h : Goes (Reference available reserved) Ok own xs (.Ok out)) : out.val.length ≤ own.val.length + xs.length := by
  have := traversal_bound h (fun v => v.val.length) 1 out.val.length (fun _ eq => by cases eq; exact Nat.le_refl _) fun x _ v w step => by
    rcases step.ok with rfl | ⟨r,_,_,step⟩
    · omega
    · rw [insert_length step]; omega
  simpa using this

private theorem short_name {t : Str} (h : Short t) : Table.Short t.bytes.val := by
  have big : 9 * 16777220 < UScalarTy.Usize.size := by decide
  unfold DescriptorSize.Short DescriptorSize.limit at h
  unfold Table.Short; omega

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

private theorem guarded_source {bytes service tags lite p ms own known}
    (h : Guarded bytes service tags lite (.Ok (p,ms,own,known))) :
    (∃ raw package a, Declares bytes tags (.Ok raw) ∧
      p.schema = {raw with extension_package := package,core_client := lite,annotators := a}) ∧
    LocalResources p.schema p.package (.Ok p.resources) ∧
    AuthzProof.Service.ApiNameResult p.resources.val p.options.api (.Ok p.logical) ∧
    ReadyForMethods p ms own known.resources ∧ ValidGuards p.schema known.resources (.Ok ()) := by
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
  exact ⟨config_source config,loc,name,⟨linked,fit,members,count,facts,merged,_,resources,rfl⟩,guards⟩

theorem catalog_facts {bytes service tags advisory lite c}
    (read : CatalogMeaning MethodReaders bytes service tags advisory lite (.Ok c)) :
    c.selected = service ∧ c.schema.tags = tags ∧ c.schema.core_client = lite ∧ CatalogFacts c := by
  obtain ⟨⟨p,own,known,methods⟩,interpret,final⟩ := Then.ok read
  obtain ⟨⟨_,ms,_,_⟩,guarded,interpret⟩ := Then.ok interpret
  obtain ⟨_,roster,eq⟩ := Then.ok interpret
  cases eq
  obtain ⟨⟨raw,package,a,decl,config⟩,loc,name,ready,guards⟩ := guarded_source guarded
  obtain ⟨b,locals,entries,localRead,resolved,once⟩ := roster_source roster
  have small := (readers_complete bytes tags advisory lite).method_sizes raw decl package a p ms own
    known.resources config loc name ready guards b locals entries localRead methods resolved
  have stated := roster_stated localRead resolved
  have sources := member_sources loc ready.members
  have count := methods_limit decl (p := p) (by rw [config]) sources ready.entries localRead resolved
  have prior := combined_sizes sources ready.combined
  obtain ⟨k,references,same⟩ := ready.references
  have all := available_sizes ready.linked prior references.gathers
  rw [same] at all
  obtain ⟨_,keys,final⟩ := Then.ok final
  obtain ⟨_,⟨filters,_⟩ | ⟨_,bad⟩,final⟩ := Then.ok final
  case inr => cases bad
  obtain ⟨out,refs,final⟩ := Then.ok final
  obtain ⟨names,named,_,_,refs⟩ := Then.ok refs
  have services := (declared_service_bounds decl).1
  have fewer : own.val.length ≤ 2048 * 16777216 := Nat.le_trans (combined_limit (fun m h => (ready.entries m h).1) ready.combined)
    (Nat.mul_le_mul_left 2048 (Nat.le_trans ready.count (by rw [config]; exact services)))
  have limit := reference_limit fewer count small
  have big : 2 * (2048 * 16777216 + 2 * 16777216 * (16777216+2)) < UScalarTy.Usize.size := by decide
  obtain ⟨_,_,size,unique⟩ := reference_names methods (by omega)
  cases (unique _).mp named
  have grown := referenced_count refs
  have types : NameTables.Named (·.resource_type) out.val := ⟨referenced_apart (combined_apart ready.combined) refs,
    fun r mem => short_name (reference_sizes all prior refs r mem).1,by omega⟩
  have named : NameTables.Named (·.rpc) methods.val := ⟨once,fun m mem => spelled_short decl (by rw [config]) (stated m mem).1,
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 count) (by decide)⟩
  obtain ⟨_,defs,final⟩ := Then.ok final
  obtain ⟨_,⟨agree,_⟩ | ⟨_,bad⟩,eq⟩ := Then.ok final
  case inr => cases bad
  cases eq
  refine ⟨rfl,?_,?_,method_inputs decl package lite a config ready.linked ready.fits,
    api_short loc name,reference_sizes all prior refs,types,count,named,small,fun m mem => (stated m mem).2,keys,⟨_,filters⟩,_,_,guards,defs,agree⟩
  · change p.schema.tags = tags;rw [config];exact (SchemaTotalBound.declared_budget decl).1
  · change p.schema.core_client = lite;rw [config]

/-- A catalog keeps the schema that its descriptor bytes declare. -/
theorem catalog_declared {bytes service tags advisory lite c}
    (read : CatalogMeaning MethodReaders bytes service tags advisory lite (.Ok c)) :
    ∃ raw package a, Declares bytes tags (.Ok raw) ∧ c.schema = {raw with extension_package := package,core_client := lite,annotators := a} := by
  obtain ⟨⟨p,own,known,methods⟩,interpret,final⟩ := Then.ok read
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
