module
public import AuthzProof.MethodEffect
public import AuthzProof.UnguardedWriter

/-! §4.2. Instantiate the shared method reader. Local methods look for
    standard shapes in their own package. Imported declarations instead
    use the API roster. Neither may infer a local standard method from a
    referenced type that happens to be visible. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives DescriptorSize

def Explicit (s : Schema) (available : Vec Resource) (api : Option Str)
    (svc : Service) (rpc : Rpc) (own : Vec Resource) : DeclaredRules where
  requirement := RequirementRule s available api
  standard := NamesStandard rpc.name.bytes.val own.val
  filter := ItemFilter available api
  attach := Attach s svc rpc own
  wildcards := fun m => DeclaredVars m.requirements (.Parent pb%"parent")
  batch := BatchRule s svc rpc available
  mutating := Mutates
  effect := DeclaredEffect

def MethodReaders : ReaderFamily := fun s available api =>
  ⟨LayoutOf s,Explicit s available api,Unguarded s⟩

theorem declared_fit {s available api svc rpc own input opts rs}
    (sizes : SizedList available) (fit : Fit opts)
    (decl : DeclaredRequirements (Explicit s available api svc rpc own) input opts rs) : RequirementsFit rs := by
  obtain ⟨_,kids,_,read,_⟩ := decl
  exact requirements_fit sizes fit kids read

theorem explicit_laws {s : Schema} (inputs : MethodInputs s) {svc} (hs : svc ∈ s.services.val)
    {rpc} (hr : rpc ∈ svc.methods.val) {own available api}
    (sizes : SizedList own) (all : SizedList available) (room : ApiRoom api)
    (path : Str) {opts} (fit : Fit opts) (free : Bool) :
    DeclaredLaws (Explicit s available api svc rpc own) s svc rpc path opts free own available api := by
  have := inputs.linked.indexed
  refine ⟨fun _ hi _ ok => requirement_gives inputs hi ok all room,
    names_standard_exact rpc.name own fun r mem => sized_name (sizes r mem),?_,?_,?_⟩
  · intro _ _ _ _ filter first text _
    have short := string_fact (((string_gives _ _).iff _).mpr text) fit.small
    exact item_filter_gives all room short first
  · intro _ hi output _ _ _ decl
    exact attach_gives inputs hs hr sizes hi output (declared_fit all fit decl)
  intro input hi output _ rs filter m decl attached
  obtain ⟨eq,small⟩ := attached_small inputs sizes (declared_fit all fit decl) rfl rfl attached
  have enough : RequirementsFit m.requirements := by rw [eq];exact declared_fit all fit decl
  have cap : m.requirements.val.length + 1 < UScalarTy.Usize.size :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right enough.1 1) (by decide)
  exact ⟨declared_vars enough _,fun vars _ => batch_gives inputs.linked hs rpc all hi output m cap _ vars,
    mutates_gives small,effect_gives small free⟩

theorem explicit_reader {s : Schema} (inputs : MethodInputs s) {svc} (hs : svc ∈ s.services.val)
    {rpc} (hr : rpc ∈ svc.methods.val) {own available api}
    (sizes : SizedList own) (all : SizedList available) (room : ApiRoom api)
    (path : Str) {opts} (fit : Fit opts) (free : Bool) :
    Gives Eq (descriptor.register.Schema.read_declared s svc rpc path opts free own available api)
      (DeclaredMethod (Explicit s available api svc rpc own) s rpc path opts free) :=
  have := inputs.linked.indexed
  declared_method_gives fit (explicit_laws inputs hs hr sizes all room path fit free)

private theorem end_small {rules free m batch result} (small : SmallMethod m)
    (read : EndDeclared rules free m batch (.Ok result)) : SmallMethod result := by
  obtain ⟨_,_,eq⟩ := read
  cases eq;exact small

private theorem after_attach_small {s available api svc rpc own input output opts free base m}
    (inputs : MethodInputs s) (sizes : SizedList own) (fit : RequirementsFit base.requirements)
    (blank : base.writer = none) (nowhere : base.address = none)
    (read : AttachDeclared (Explicit s available api svc rpc own) input output opts free base (.Ok m)) :
    SmallMethod m := by
  have := inputs.linked.indexed
  obtain ⟨_,attached,_,_,read⟩ := Then.ok read
  have small := (attached_small inputs sizes fit blank nowhere attached).2
  obtain ⟨_,_,⟨_,_,_,⟨_,bad⟩ | ⟨_,done⟩⟩ | ⟨_,done⟩⟩ := Then.ok read
  · cases bad
  · exact end_small small done
  · exact end_small small done

theorem explicit_small {s available api svc rpc own path opts free m}
    (inputs : MethodInputs s) (sizes : SizedList own) (all : SizedList available) (fit : Fit opts)
    (read : DeclaredMethod (Explicit s available api svc rpc own) s rpc path opts free (.Ok m)) :
    SmallMethod m := by
  have := inputs.linked.indexed
  obtain ⟨_ | input,_,read⟩ := read
  · cases read
  obtain ⟨_ | output,_,read⟩ := read
  · cases read
  obtain ⟨records,kids,⟨_,bad⟩ | ⟨_,read⟩⟩ := Then.ok read
  · cases bad
  obtain ⟨rs,reqs,⟨_,bad⟩ | ⟨_,read⟩⟩ := Then.ok read
  · cases bad
  have bounds := requirements_fit all fit kids reqs
  obtain ⟨_,_,⟨_,read⟩ | ⟨_,⟨_,bad⟩ | ⟨_,_,_,read⟩⟩⟩ := Then.ok read
  · exact after_attach_small inputs sizes bounds rfl rfl read
  · cases bad
  obtain ⟨_,_,read⟩ := Then.ok read
  exact after_attach_small inputs sizes bounds rfl rfl read

theorem local_method_small {s available api svc required own rpc m}
    (inputs : MethodInputs s) (sizes : SizedList own) (all : SizedList available)
    (read : RpcMeaning s (MethodReaders s available api) svc required own rpc (.Ok m)) : SmallMethod m := by
  have := inputs.linked.indexed
  have residual {path d e} (h : Residual path rpc d e (.Ok m)) : SmallMethod m := by
    cases h;simp [SmallMethod]
  obtain ⟨_,_,_,_,_,_,read⟩ := read
  obtain ⟨opt,ann,read⟩ := Then.ok read
  cases opt with
  | none =>
    rcases read with ⟨_,bad⟩ | ⟨_,done⟩
    · cases bad
    exact residual (after_check done)
  | some opts =>
    obtain ⟨_,_,read⟩ := Then.ok read
    obtain ⟨_,_,read⟩ := Then.ok read
    obtain ⟨_,_,read⟩ := Then.ok read
    rcases read with ⟨_,⟨_,bad⟩ | ⟨_,read⟩⟩ | ⟨_,read⟩
    · cases bad
    · obtain ⟨_,_,read⟩ := Then.ok read
      obtain ⟨_,_,_,_,standard⟩ := Then.ok read
      exact standard_small inputs sizes standard
    rcases read with ⟨_,⟨_,bad⟩ | ⟨_,done⟩⟩ | ⟨_,⟨_,⟨_,bad⟩ | ⟨_,done⟩⟩ | ⟨_,bad⟩⟩
    · cases bad
    · exact residual (after_check done)
    · cases bad
    · exact explicit_small inputs sizes all (annotation_fit ann) done
    · cases bad

theorem imported_method_small {p : Selection} {own available advisory e m}
    (inputs : MethodInputs p.schema) (sizes : SizedList own) (all : SizedList available) (valid : SoundEntry e)
    (read : ImportedMethod p.schema (ReadImportsWith MethodReaders p own available) advisory e (.Ok m)) :
    SmallMethod m := by
  have := inputs.linked.indexed
  obtain ⟨⟨_,_⟩,_,_ | svc,_,read⟩ := Then.ok read
  · cases read
  obtain ⟨_ | rpc,_,read⟩ := read
  · cases read
  rcases read with ⟨_,done⟩ | ⟨_,read⟩
  · cases done;simp [SmallMethod]
  obtain ⟨out,read,eq⟩ := read
  cases out
  case Err =>
    cases advisory <;> cases eq
    simp [SmallMethod,UnknownMethod]
  cases eq
  unfold ImportedDeclaration at read
  cases authz : e.authz <;> rw [authz] at read
  · cases read
  obtain ⟨_,_,⟨_,bad⟩ | ⟨_,read⟩⟩ := Then.ok read
  · cases bad
  obtain ⟨_,_,read⟩ := Then.ok read
  obtain ⟨_,_,read⟩ := Then.ok read
  rcases read with ⟨_,⟨_,bad⟩ | ⟨_,done⟩⟩ | ⟨_,⟨_,⟨_,bad⟩ | ⟨_,done⟩⟩ | ⟨_,bad⟩⟩
  · cases bad
  · cases after_check done;simp [SmallMethod]
  · cases bad
  · obtain ⟨_,_,done⟩ := done
    obtain ⟨_,roster,done⟩ := Then.ok done
    exact explicit_small inputs (import_resources_sized sizes roster) all (valid.2.2 _ authz) done
  · cases bad

#print axioms explicit_reader
#print axioms local_method_small
#print axioms imported_method_small
end AuthzProof.SchemaRules
