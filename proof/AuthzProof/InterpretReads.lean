module
public import AuthzProof.InterpretBounds
public import AuthzProof.MethodRoster
public import AuthzProof.DeclaredMethods
public import AuthzProof.ExplicitMethods
public import AuthzProof.WritableReads

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives

/-- The catalog retains the combined resources. The larger table is
available for resolving references, including imported resources. -/
def Supplies (bytes : Slice Std.U8) (service : Str) (tags : descriptor.extensions.AuthzExtensions) (lite : Bool) :
    Ans (Selection × Vec Member × Vec Resource × KnownTypes) → Prop :=
  Then (Combines bytes service tags lite) fun (p, ms, own) =>
    Then (AvailableResources p.schema own) fun known => Ok (p, ms, own, known)

def ValidGuards (s : Schema) (available : Vec Resource) : Ans Unit → Prop :=
  Then (Writable s available) fun reachable => GuardMessages s reachable.val

theorem validate_gives {bytes tags raw} (decl : Declares bytes tags (.Ok raw)) (package : Str) (lite : Bool) (a : descriptor.extensions.Annotators)
    (linked : Ready {raw with extension_package := package, core_client := lite, annotators := a}) (fits : FitsPackage {raw with extension_package := package, core_client := lite, annotators := a}) (available : Vec Resource)
    (room : available.val.length + raw.messages.val.length + 1 < UScalarTy.Usize.size) :
    Gives Eq (descriptor.field_guards.validate { raw with extension_package := package, core_client := lite, annotators := a } (alloc.vec.Vec.deref available))
      (ValidGuards {raw with extension_package := package, core_client := lite, annotators := a} available) := by
  obtain ⟨small, fit⟩ := declared_guard_bounds decl
  unfold descriptor.field_guards.validate ValidGuards
  refine tries (writable_gives linked fit _ room) (fun reachable _ => ?_) (fun _ => ⟨_, rfl, rfl⟩)
  exact guard_messages_give linked fits small fit reachable

def Guarded (bytes : Slice Std.U8) (service : Str) (tags : descriptor.extensions.AuthzExtensions) (lite : Bool) :
    Ans (Selection × Vec Member × Vec Resource × KnownTypes) → Prop :=
  Then (Supplies bytes service tags lite) fun (p, ms, own, known) =>
    Then (ValidGuards p.schema known.resources) fun _ => Ok (p, ms, own, known)

set_option hygiene false in
macro "through_guards " stage:ident column:num : tactic => `(tactic| (
  unfold descriptor.register.Catalog.read Guarded Supplies Combines Collects Selects Configured Located
  simp only [then_then]
  refine $stage:ident (decode_gives bytes tags) (fun raw hs => ?_) (fun _ => rfl)
  have initial := declared_linked hs
  obtain ⟨i, hi, spec⟩ := CatalogInterpret.service_index_meaning raw service
  simp only [alloc.string.String.from_str, alloc.string.String.deref, alloc.string.String.as_str, bind_ok, hi]
  have uniq : ∀ j, CatalogInterpret.ServiceIndexMeaning raw service j ↔ j = i :=
    fun j => ⟨fun h => selection_unique h spec, fun h => h.symm ▸ spec⟩
  conv => arg $column:num; simp only [uniq, exists_eq_left]
  cases i
  case none =>
    simp only [then_refuse]
    first | exact refuses _ | exact ⟨.Err .MissingService, fun _ => Iff.rfl, fun _ h => by cases h; rfl⟩
  rename_i j
  simp only [then_then]
  have resolving : Gives Eq (descriptor.extensions.Schema.annotation_package {raw with core_client := lite})
      (Owner raw raw.extensions.val) := owner_gives (s := raw) initial
  rw [configured _ _ fun _ _ => rfl]
  refine $stage:ident resolving (fun package hpkg => ?_) (fun _ => rfl)
  have plain : Linked {raw with extension_package := package, core_client := lite} :=
    configure_linked initial package lite raw.annotators
  have small : FitsPackage {raw with extension_package := package, core_client := lite} := owner_size initial hpkg
  simp only [then_ok']
  refine $stage:ident (family_gives plain small) (fun _ conforms => ?_) (fun _ => rfl)
  obtain ⟨a, found, linked, same⟩ := annotated_known plain small
  let s : Schema := {raw with extension_package := package, core_client := lite, annotators := a}
  have fits : FitsPackage s := small
  rw [found, same]
  obtain ⟨lt, _, _⟩ := spec
  have here := List.getElem?_eq_getElem lt
  have placed := initial.service_file _ (List.getElem_mem lt)
  have file := List.getElem?_eq_getElem placed
  simp only [index_known here, index_known file, bind_ok, textClone]
  conv => arg $column:num; simp only [then_ok', Within, here, file, Option.some.injEq, exists_eq_left', then_then]
  refine $stage:ident (service_options_give linked fits placed) (fun opts decl => ?_) (fun _ => rfl)
  refine $stage:ident (local_gives' linked _) (fun rs loc => ?_) (fun _ => rfl)
  refine $stage:ident (of_iff (AuthzProof.Service.api_name_total _ _) (AuthzProof.Service.api_name _ _)) (fun logical apiName => ?_) (fun _ => rfl)
  let p : Selection := ⟨s, j, s.files.val[s.services.val[j.val].file.val].package, opts, rs, logical⟩
  conv => arg $column:num; simp only [then_ok']
  refine $stage:ident (members_give p linked fits lt) (fun ms hm => ?_) (fun _ => rfl)
  obtain ⟨count, facts⟩ := members_limits (p := p) here decl loc hm
  have few : ms.val.length ≤ 1099511627776 := Nat.le_trans count linked.wide.services
  have small : Limited ms.val := fun m h => (facts m h).1
  conv => arg $column:num; simp only [then_ok']
  refine $stage:ident (combine_gives ms few small) (fun own combined => ?_) (fun _ => rfl)
  have bound := Nat.le_trans (combined_limit small combined) (Nat.mul_le_mul_left 2048 few)
  conv => arg $column:num; simp only [then_ok']
  have extent := SchemaTotalBound.declared_budget hs
  have fields : SchemaTotalBound.schemaFields s ≤ 16777216 :=
    Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans extent.2.2.2.2 extent.2.2.2.1)
  have writes : ∀ k, Gathers s own (.Ok k) → ∀ r ∈ k.resources.val, ShapeInput s r := fun k got r hr =>
    ⟨linked, fits, (available_sizes linked (combined_sizes (member_sources (p := p) loc hm) combined) got r hr).2.2.1, (declared_guard_bounds hs).2⟩
  refine $stage:ident (available_gives linked own bound fields writes) (fun known hav => ?_) (fun _ => rfl)
  have room := gathered_room linked bound hav.gathers
  conv => arg $column:num; simp only [then_ok']
  refine $stage:ident (validate_gives hs package lite a linked fits known.resources room) (fun _ validGuards => ?_) (fun _ => rfl)))

set_option maxRecDepth 4096 in
theorem interpret_combined (bytes : Slice Std.U8) (service : Str) (tags advisory lite) :
    PrefixOf (descriptor.register.Catalog.read bytes service tags advisory lite) (Guarded bytes service tags lite) := by
  through_guards prefix_then 2
  exact ⟨_, fun _ => Iff.rfl, fun _ h => by cases h⟩

#print axioms interpret_combined

def InterpretedMethods (family : ReaderFamily) (bytes : Slice Std.U8) (service : Str)
    (tags : descriptor.extensions.AuthzExtensions) (advisory lite : Bool) :
    Ans (Selection × Vec Resource × KnownTypes × MethodList) → Prop :=
  Then (Guarded bytes service tags lite) fun (p,ms,own,known) =>
    Then (MethodRoster family p ms own known.resources advisory) fun methods =>
      Ok (p,own,known,methods)

def CoversMethods (family : ReaderFamily) (bytes : Slice Std.U8)
    (tags : descriptor.extensions.AuthzExtensions) (lite : Bool) : Prop :=
  ∀ raw, Declares bytes tags (.Ok raw) → ∀ package a p ms own available,
    p.schema = { raw with extension_package := package, core_client := lite, annotators := a } →
    LocalResources p.schema p.package (.Ok p.resources) →
    AuthzProof.Service.ApiNameResult p.resources.val p.options.api (.Ok p.logical) →
    ReadyForMethods p ms own available → ValidGuards p.schema available (.Ok ()) →
    ReaderLaws family p ms own available

/-- The name of a declared RPC is short: a file of the largest size spells its parts. -/
theorem spelled_short {bytes tags raw s m} (decl : Declares bytes tags (.Ok raw)) (same : s.services = raw.services)
    (h : Spelled s m) : Table.Short m.rpc.bytes.val := by
  obtain ⟨svc,hs,rpc,hr,word⟩ := h
  rw [same] at hs
  obtain ⟨long,all⟩ := (declared_path_bounds decl).1 svc hs
  have := all rpc hr
  have size := congrArg List.length word
  rw [List.length_append,List.length_cons] at size
  have big : 9 * (33554436 + 16777217 + 2) < UScalarTy.Usize.size := by decide
  unfold Table.Short;omega

set_option hygiene false in
macro "through_methods " stage:ident roster:ident settled:ident computation:num column:num : tactic => `(tactic| (
  through_guards $stage:ident $column:num
  have about : ReadyForMethods p ms own known.resources :=
    ⟨linked,fits,hm,count,facts,combined,known,hav,rfl⟩
  have rules := coverage raw hs package a p ms own known.resources rfl loc apiName about validGuards
  have localLaw := methods_of hs package lite a known.resources logical advisory linked fits count facts rules.locals
  conv => arg $column:num; simp only [then_ok',MethodRoster,then_then]
  refine $roster:ident localLaw (fun required locals entries read => ?_) (fun _ _ _ => rfl)
  obtain ⟨services,sizes⟩ := declared_service_bounds hs
  have valid := members_valid (s := s) services count facts
  obtain ⟨lm,le,sound⟩ := roster_bound valid.1 facts (fun v hv => (sizes v hv).1) read
  have cap : 2 * 16777216 * 16777216 + 1 < UScalarTy.Usize.size := by decide
  have collect := implemented_gives entries (fun e he => (sound e he).1) (by omega)
  conv => arg $column:num; simp only [ImportedRoster,then_then]
  refine $settled:ident collect (fun named got => ?_) (fun _ _ => rfl)
  have nn := implemented_length got
  have paths : ∀ svc ∈ s.services.val, PathRoom svc := by
    intro svc mem rpc hr
    obtain ⟨sn,rpcs⟩ := (declared_path_bounds hs).1 svc mem
    have rn := rpcs rpc hr
    omega
  have long := longrunning_gives s ms named (fun m mem => (valid.2 m mem).1)
    (by have := valid.1; omega)
  have solve := resolve_gives s own known.resources logical (ReadImportsWith family p own known.resources)
    advisory locals entries (by omega) sound (fun e mem => rules.imports e (sound e mem))
  obtain ⟨actual,_,run,rfl,unique⟩ := long
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  unfold s at run unique
  conv => arg $computation:num; simp only [alloc.vec.Vec.deref_eq]
  rw [run,bind_ok]
  conv => arg $column:num; simp only [unique,exists_eq_left]
  cases required
  case' true =>
    conv => arg $column:num; simp only [pick_true trivial,then_then]
    refine $stage:ident (completeness_gives s paths actual entries) (fun _ _ => ?_) (fun _ => rfl)
  case' false =>
    conv => arg $column:num; simp only [pick_false Bool.false_ne_true,then_then]
  all_goals
    refine $settled:ident solve (fun methods resolved => ?_) (fun _ _ => rfl)
    have limit := methods_limit hs (p := p) rfl (member_sources loc hm) facts read resolved
    have once := once_gives methods (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 limit) (by decide))
      fun m mem => spelled_short hs rfl (rules.spelled _ _ _ _ _ read resolved m mem)
    conv => arg $column:num; simp only [Served,then_then]
    refine $stage:ident once (fun _ _ => ?_) (fun _ => rfl)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem interpret_methods (bytes : Slice Std.U8) (service : Str) (tags advisory lite)
    {family} (coverage : CoversMethods family bytes tags lite) :
    PrefixOf (descriptor.register.Catalog.read bytes service tags advisory lite)
      (InterpretedMethods family bytes service tags advisory lite) := by
  unfold InterpretedMethods
  through_methods prefix_then prefix_local prefix_settled 1 2
  all_goals
    cases logical with
    | some name =>
      conv => arg 2; simp only [p,pick_false (by simp : ¬ some name = none),then_ok']
      exact ⟨_,fun _ => Iff.rfl,fun _ h => by cases h⟩
    | none =>
      obtain ⟨pure,checked,spec⟩ := pure_handler methods
      simp only [bind_ok,core.option.Option.is_none,checked]
      conv => arg 2; simp only [p,pick_true trivial]
      cases pure with
      | true =>
        conv => arg 2; simp only [pick_true (spec.mp rfl),then_ok']
        exact ⟨.Ok (p,own,known,methods),fun _ => Iff.rfl,fun _ h => by cases h⟩
      | false =>
        conv => arg 2; simp only [pick_false (mt spec.mpr Bool.false_ne_true),then_refuse]
        exact ⟨.Err .InvalidServiceName,fun _ => Iff.rfl,fun _ h => by cases h;rfl⟩

#print axioms interpret_methods

def CatalogMeaning (family : ReaderFamily) (bytes : Slice Std.U8) (service : Str)
    (tags : descriptor.extensions.AuthzExtensions) (advisory lite : Bool) : Ans descriptor.Catalog → Prop :=
  Then (InterpretedMethods family bytes service tags advisory lite)
    fun (p,own,known,methods) => CatalogFields service p own known methods

structure InterpretationLaws (family : ReaderFamily) (bytes : Slice Std.U8)
    (tags : descriptor.extensions.AuthzExtensions) (advisory lite : Bool) : Prop where
  coverage : CoversMethods family bytes tags lite
  method_sizes : ∀ raw, Declares bytes tags (.Ok raw) → ∀ package a p ms own available,
    p.schema = { raw with extension_package := package, core_client := lite, annotators := a } →
    LocalResources p.schema p.package (.Ok p.resources) →
    AuthzProof.Service.ApiNameResult p.resources.val p.options.api (.Ok p.logical) →
    ReadyForMethods p ms own available → ValidGuards p.schema available (.Ok ()) →
    ∀ b locals entries, MethodsOf p.schema ms advisory (family p.schema available p.logical)
      (.Ok (b,locals,entries)) →
    ∀ methods, Resolve p.schema (ReadImportsWith family p own available) advisory locals entries (.Ok methods) →
    ∀ m ∈ methods.val, SmallMethod m

/-! Discharge the two interfaces at the composition boundary. In particular
    neither the existence of a valid roster nor its size is a premise of
    interpretation. These facts follow on the branches that reach it. -/
theorem readers_complete (bytes : Slice Std.U8) (tags advisory lite) :
    InterpretationLaws MethodReaders bytes tags advisory lite := by
  constructor
  · intro raw decl package a p ms own available configured selected api ready _
    have := ready.linked.indexed
    have inputs := method_inputs decl package lite a configured ready.linked ready.fits
    have sizes := combined_sizes (member_sources selected ready.members) ready.combined
    obtain ⟨_,references,rfl⟩ := ready.references
    have all := available_sizes ready.linked sizes references.gathers
    have room : ApiRoom p.logical := api_short selected api
    have roomy : own.val.length + p.schema.messages.val.length < UScalarTy.Usize.size := by
      have few := Nat.le_trans ready.count inputs.linked.wide.services
      have roster := combined_limit (fun m h => (ready.entries m h).1) ready.combined
      have wide := inputs.linked.wide.messages
      have big : 2048 * 1099511627776 + 1099511627776 < UScalarTy.Usize.size := by decide
      omega
    refine ⟨⟨?_,?_,?_⟩,fun entry _ => ⟨?_,?_⟩,fun _ _ _ _ _ read resolved m mem => (roster_stated read resolved m mem).1⟩
    · intro svc hs f _ localList loc rpc hr path _ opts _ _ _
      exact standard_layout inputs hs (local_sizes loc) hr path opts
    · intro svc hs f _ localList loc rpc hr path _ opts fit _ free
      exact explicit_laws inputs hs hr (local_sizes loc) all room path fit free
    · intro svc hs f here localList loc rpc hr
      exact unguarded_gives inputs.fields here (inputs.paths svc hs f here rpc hr) fun r mem => ⟨local_sizes loc r mem,inputs.shape (local_sizes loc r mem)⟩
    · intro svc hs rpc hr _ opts _ fit _ free
      have here := List.getElem?_eq_getElem (inputs.linked.service_file svc hs)
      refine within_gives here (known (index_known here) ?_)
      refine tries (import_resources_gives inputs.linked inputs.fits inputs.options inputs.fields _ rpc own roomy) (fun rs read => ?_) (by passes)
      exact explicit_reader inputs hs hr (import_resources_sized sizes read) all room entry.method fit free
    · intro svc hs rpc hr
      have here := List.getElem?_eq_getElem (inputs.linked.service_file svc hs)
      refine within_gives here (known (index_known here) ?_)
      refine tries (import_resources_gives inputs.linked inputs.fits inputs.options inputs.fields _ rpc own roomy) (fun rs read => ?_) (by passes)
      have small := import_resources_sized sizes read
      exact unguarded_gives inputs.fields here (inputs.paths svc hs _ here rpc hr) fun r mem => ⟨small r mem,inputs.shape (small r mem)⟩
  intro raw decl package a p ms own available configured selected _ ready _ required locals entries
    read methods resolved
  have := ready.linked.indexed
  have inputs := method_inputs decl package lite a configured ready.linked ready.fits
  have sizes := combined_sizes (member_sources selected ready.members) ready.combined
  obtain ⟨_,references,rfl⟩ := ready.references
  have all := available_sizes ready.linked sizes references.gathers
  have serviceSize : p.schema.services.val.length ≤ 16777216 ∧
      ∀ svc ∈ p.schema.services.val, svc.methods.val.length ≤ 16777216 := by
    rw [configured]
    obtain ⟨n,h⟩ := declared_service_bounds decl
    exact ⟨n,fun svc hs => (h svc hs).1⟩
  have sound := (roster_bound (Nat.le_trans ready.count serviceSize.1) ready.entries
    serviceSize.2 read).2.2
  refine all_small read resolved ?_ ?_
  · intro svc _ _ _ _ localList loc rpc _ m h
    exact local_method_small inputs (local_sizes loc) all h
  · intro e he m h
    exact imported_method_small inputs sizes all (sound e he) h

set_option hygiene false in
macro "assemble_keys" : tactic => `(tactic| (
  refine full_then (collect_keys_gives methods work.1) (fun keys _ => ?_) (fun _ => rfl)
  refine full_then (filters_give known.resources methods keys) (fun _ _ => ?_) (fun _ => rfl)
  refine full_then (references_give own known methods _ (api_short loc apiName) work.2)
    (fun resources _ => ?_) (fun _ => rfl)
  refine full_then definitions (fun guards _ => ?_) (fun _ => rfl)
  exact full_then (guards_agree guards keys) (fun _ _ => ret rfl) (fun _ => rfl)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem assemble_catalog {bytes : Slice Std.U8} (service : Str) {tags advisory lite family}
    (laws : InterpretationLaws family bytes tags advisory lite) :
    Gives Eq (descriptor.register.Catalog.read bytes service tags advisory lite)
      (CatalogMeaning family bytes service tags advisory lite) := by
  have coverage := laws.coverage
  unfold CatalogMeaning InterpretedMethods
  through_methods full_then full_local full_settled 2 3
  all_goals
    have resources := gathered_bound hs package lite a
      (Nat.le_trans (combined_limit small combined) (Nat.mul_le_mul_left 2048 valid.1)) hav.gathers
    have definitions := definitions_give_all s known.resources resources fields (WriterShape s)
      (all_shapes hs package lite a (p := p) (ms := ms) (own := own) (available := known.resources) rfl loc about)
    have work := catalog_room (Nat.le_trans (combined_limit small combined)
      (Nat.mul_le_mul_left 2048 valid.1)) limit
      (laws.method_sizes raw hs package a p ms own known.resources rfl loc apiName about validGuards _
        locals entries read methods resolved)
    cases logical with
    | some name =>
      conv => arg 3; simp only [p,pick_false (by simp : ¬ some name = none),then_ok',CatalogFields]
      assemble_keys
    | none =>
      obtain ⟨pure,checked,spec⟩ := pure_handler methods
      simp only [bind_ok,core.option.Option.is_none,checked]
      conv => arg 3; simp only [p,pick_true trivial]
      cases pure with
      | true =>
        conv => arg 3; simp only [pick_true (spec.mp rfl),then_ok',CatalogFields]
        assemble_keys
      | false =>
        conv => arg 3; simp only [pick_false (mt spec.mpr Bool.false_ne_true),then_refuse]
        exact ret rfl

/-- Totality and unique meaning for arbitrary descriptor bytes, selection,
    extension numbers and server/client mode, including all refusals. -/
theorem catalog_gives (bytes : Slice Std.U8) (service : Str) (tags advisory lite) :
    Gives Eq (descriptor.register.Catalog.read bytes service tags advisory lite)
      (CatalogMeaning MethodReaders bytes service tags advisory lite) :=
  assemble_catalog service (readers_complete bytes tags advisory lite)

theorem interpret_with_iff (bytes : Slice Std.U8) (service : Str) (tags) (answer : Ans descriptor.Catalog) :
    descriptor.register.Catalog.interpret_with bytes service tags = .ok answer ↔
      CatalogMeaning MethodReaders bytes service tags false false answer :=
  (catalog_gives bytes service tags false false).iff answer

theorem interpret_exact (bytes : Slice Std.U8) (service : Str) :
    Gives Eq (descriptor.register.Catalog.interpret bytes service)
      (CatalogMeaning MethodReaders bytes service descriptor.extensions.AuthzExtensions.REFERENCE false false) :=
  catalog_gives bytes service _ false false

#print axioms catalog_gives
#print axioms interpret_with_iff
#print axioms interpret_exact
end AuthzProof.SchemaRules
