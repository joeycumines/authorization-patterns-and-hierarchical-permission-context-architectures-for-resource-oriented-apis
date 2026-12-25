module
public import AuthzProof.BatchReads
public import AuthzProof.Identify

/-! §4.2. No geometry or capacity oracle is needed for a standard
    method. Membership in the selected package gives its name, domain
    and writer bounds. The address contributes one permission and the
    allow-missing flag contributes at most one more. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives DescriptorSize

structure MethodInputs (s : Schema) : Prop where
  linked : Ready s
  fits : FitsPackage s
  fields : SchemaTotalBound.schemaFields s ≤ 16777216
  names : FieldsKnown s
  options : ∀ m ∈ s.messages.val, ∀ c ∈ m.fields.val, Fit c.options
  paths : ∀ svc ∈ s.services.val, ∀ f, s.files.val[svc.file.val]? = some f →
    ∀ rpc ∈ svc.methods.val, f.package.bytes.val.length + rpc.name.bytes.val.length + 9 < UScalarTy.Usize.size

theorem method_inputs {bytes tags raw} (decl : Declares bytes tags (.Ok raw)) (package : Str) (lite : Bool) (a : descriptor.extensions.Annotators)
    {s} (configured : s = {raw with extension_package := package,core_client := lite,annotators := a})
    (linked : Ready s) (fits : FitsPackage s) : MethodInputs s := by
  have extent := SchemaTotalBound.declared_budget decl
  subst s
  refine ⟨linked,fits,Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans extent.2.2.2.2 extent.2.2.2.1),
    declared_column_names (s := raw) decl,(declared_guard_bounds decl).2,?_⟩
  intro svc mem f here rpc hr
  obtain ⟨services,files⟩ := declared_path_bounds decl
  have pkg := files f (List.mem_of_getElem? here)
  have name := (services svc mem).2 rpc hr
  have : 67108864 < UScalarTy.Usize.size := by decide
  omega

theorem MethodInputs.shape {s r} (inputs : MethodInputs s) (size : SizedResource r) : ShapeInput s r :=
  ⟨inputs.linked,inputs.fits,size.2.2.1,inputs.options⟩

def LayoutOf (s : Schema) (svc : Service) (rpc : Rpc) (rs : Vec Resource) : StandardLayout :=
  ⟨fun input output => Identified s svc rpc input output rs,ShapeWriter s,fun input output m => BatchRule s svc rpc rs input output m none⟩

theorem reqs_bound {a key extra} : (RequirementsOf a key extra).length ≤ 2 := by
  cases extra <;> simp [RequirementsOf]

theorem MethodInputs.identify {s : Schema} (inputs : MethodInputs s) {svc} (hs : svc ∈ s.services.val) {rpc} (hr : rpc ∈ svc.methods.val)
    {rs} (sizes : SizedList rs) {input} (hi : input ∈ s.messages.val) (output : Message) :
    Gives Eq (descriptor.register.Schema.identify s svc rpc input output rs) (Identified s svc rpc input output rs) := by
  have here := List.getElem?_eq_getElem (inputs.linked.service_file svc hs)
  exact identify_gives inputs.linked inputs.names inputs.fields here (inputs.paths svc hs _ here rpc hr) hi output fun r mem => ⟨sizes r mem,inputs.shape (sizes r mem)⟩

theorem standard_layout {s : Schema} (inputs : MethodInputs s) {svc} (hs : svc ∈ s.services.val)
    {rs} (sizes : SizedList rs) {rpc : Rpc} (hr : rpc ∈ svc.methods.val) (path : Str) (opts : Record) :
    LayoutLaws (LayoutOf s svc rpc rs) s svc rpc path opts rs := by
  have := inputs.linked.indexed
  refine ⟨fun _ hi output _ => inputs.identify hs hr sizes hi output,fun _ _ _ _ h => ?_,
    fun i _ r mem _ _ _ => shape_writer_gives (inputs.shape (sizes r mem)) inputs.names i _,?_⟩
  · obtain ⟨_,r,_,_,at_,_⟩ := Identified.at h; exact ⟨r,at_⟩
  intro input hi output _ r _ op a vars _ key _ extra _ reqs eq writer _
  exact batch_gives inputs.linked hs rpc sizes hi output _ (by
    change reqs.val.length + 1 < UScalarTy.Usize.size
    rw [eq]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right reqs_bound 1) (by decide)) none vars

theorem standard_reader {s : Schema} (inputs : MethodInputs s) {svc} (hs : svc ∈ s.services.val)
    {f} (here : s.files.val[svc.file.val]? = some f)
    {rs} (localDecl : LocalResources s f.package (.Ok rs)) {rpc} (hr : rpc ∈ svc.methods.val)
    (path : Str) (opts : Record) :
    Gives Eq (descriptor.register.Schema.read_standard s svc rpc path opts rs)
      (StandardMethod (LayoutOf s svc rpc rs) s rpc path f.package opts rs) :=
  have := inputs.linked.indexed
  standard_gives here (inputs.paths svc hs f here rpc hr) (shape_room localDecl)
    (standard_layout inputs hs (local_sizes localDecl) hr path opts)

private theorem extra_small {s input r a extra} (size : SizedResource r)
    (decl : Upsert s input r a (.Ok (some extra))) : SmallBinding extra.binding := by
  have parent {flag enabled} (h : OnParent r a flag enabled (.Ok (some extra))) :
      SmallBinding extra.binding := by
    unfold OnParent at h
    cases eq : a.binding.target <;> rw [eq] at h <;> try solve | cases h
    rcases h with ⟨_,_,_,same⟩ | ⟨_,bad⟩
    · cases same; exact size.2.2.2.2.1
    cases bad
  unfold Upsert at decl
  cases op : a.operation <;> rw [op] at decl
  case Update =>
    obtain ⟨_,_,h⟩ := Then.ok decl
    exact parent h
  case BatchUpdate =>
    obtain ⟨_,_,h⟩ := Then.ok decl
    obtain ⟨_,_,h⟩ := Then.ok h
    exact parent h
  all_goals cases decl

private theorem standard_requirements_small {s svc rpc rs path input output r op a vars m}
    (inputs : MethodInputs s) (size : SizedResource r) (small : SmallBinding a.binding)
    (read : StandardRequirements (LayoutOf s svc rpc rs) s rpc path input output r op a vars (.Ok m)) :
    SmallMethod m := by
  have := inputs.linked.indexed
  obtain ⟨key,_,read⟩ := read
  obtain ⟨extra,up,reqs,eq,read⟩ := Then.ok read
  obtain ⟨writer,hw,read⟩ := Then.ok read
  obtain ⟨_,_,same⟩ := Then.ok read
  cases same
  unfold SmallMethod
  dsimp only [StandardBase]
  rw [eq]
  refine ⟨Nat.le_trans reqs_bound (by decide),?_,?_,fun _ e => by cases e; exact small⟩
  · intro req mem
    cases extra with
    | none =>
      simp [RequirementsOf] at mem;subst req;exact small
    | some other =>
      simp [RequirementsOf] at mem
      rcases mem with rfl | rfl
      · exact small
      exact extra_small size up
  intro w eq;subst writer
  exact writer_small hw (inputs.shape size) inputs.fields small

theorem standard_small {s svc rpc rs path pkg opts m}
    (inputs : MethodInputs s) (sizes : SizedList rs)
    (read : StandardMethod (LayoutOf s svc rpc rs) s rpc path pkg opts rs (.Ok m)) :
    SmallMethod m := by
  have := inputs.linked.indexed
  rcases read with ⟨_,read⟩ | ⟨_,bad⟩
  case inr => cases bad
  obtain ⟨_ | input,_,read⟩ := read
  · cases read
  obtain ⟨_ | output,_,read⟩ := read
  · cases read
  obtain ⟨found,matched,read⟩ := Then.ok read
  obtain ⟨⟨i,a⟩,rfl,⟨_,bad⟩ | ⟨_,r,here,read⟩⟩ := Then.ok read
  · cases bad
  obtain ⟨_,r',_,_,here',_,addr⟩ := Identified.at matched
  cases here.symm.trans here'
  have size := sizes r (List.mem_of_getElem? here)
  obtain ⟨vars,_,⟨_,read⟩ | ⟨_,bad⟩⟩ := Then.ok read
  case inr => cases bad
  have small : SmallBinding (WithVariables a vars).binding :=
    address_patterns (a := a) addr size.2.2.2.2.1
  obtain ⟨_,_,⟨_,check⟩ | ⟨_,done⟩⟩ := Then.ok read
  · obtain ⟨_,_,done⟩ := Then.ok check
    exact standard_requirements_small inputs size small done
  exact standard_requirements_small inputs size small done

#print axioms standard_reader
#print axioms standard_small
end AuthzProof.SchemaRules
