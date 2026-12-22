module
public import AuthzProof.SchemaDecodeExact

/-! §4.2. File dependency order, visibility of option imports and the
required descriptor metamodel. -/

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaDecodeFilesImportsExact

abbrev Answer (α : Type) := core.result.Result α descriptor.RegistrationError

def ResolvedAll (deps resolved : Slice Str) : Prop :=
  ∀ d ∈ deps.val, d ∈ resolved.val

def FileReady (f : descriptor.schema.File) (resolved : Slice Str) : Prop :=
  ResolvedAll f.dependencies resolved ∧ ResolvedAll f.option_dependencies resolved

theorem resolved_all_exact (deps resolved : Slice Str) :
    ∃ b, descriptor.schema.files.resolved_all deps resolved = .ok b ∧
      (b = true ↔ ResolvedAll deps resolved) := by
  apply Scan.all (descriptor.schema.files.resolved_all_loop.body resolved)
    (fun d => d ∈ resolved.val) rfl _ deps.val
  intro d tail
  by_cases h : d ∈ resolved.val <;> simp [descriptor.schema.files.resolved_all_loop.body,containsString,h]

theorem file_ready_exact (f : descriptor.schema.File) (resolved : Slice Str) :
    ∃ b, descriptor.schema.files.File.ready f resolved = .ok b ∧ (b = true ↔ FileReady f resolved) := by
  obtain ⟨b,e,h⟩ := resolved_all_exact f.dependencies resolved
  obtain ⟨c,ec,hc⟩ := resolved_all_exact f.option_dependencies resolved
  refine ⟨b && c,?_,by simp [FileReady, h, hc]⟩
  cases b <;> simp [descriptor.schema.files.File.ready, e,ec]

-- `direct_imports`: copied dependencies followed by option dependencies iff
-- the `options` flag is set.

def DirectImportsMeaning (self : descriptor.schema.File) (options : Bool)
    (out : alloc.vec.Vec Str) : Prop :=
  out.val = self.dependencies.val ++
    (if options then self.option_dependencies.val else [])

theorem direct_imports_total (self : descriptor.schema.File) (options : Bool)
    (room : self.dependencies.val.length +
      (if options then self.option_dependencies.val.length else 0) <
      UScalarTy.Usize.size) :
    ∃ out, descriptor.schema.imports.File.direct_imports self options = .ok out ∧
      DirectImportsMeaning self options out := by
  have copy : alloc.vec.CloneVec.clone alloc.string.CloneString
      self.dependencies = .ok self.dependencies :=
    alloc.vec.CloneVec.clone_eq_self_iff.mpr (fun x _ => AuthzProof.textClone x)
  unfold descriptor.schema.imports.File.direct_imports
  rw [copy]
  simp only [bind_ok]
  cases options with
  | false =>
    refine ⟨self.dependencies, rfl, ?_⟩
    simp [DirectImportsMeaning]
  | true =>
    have hroom : self.dependencies.val.length +
        self.option_dependencies.val.length < UScalarTy.Usize.size := by
      simpa using room
    let out : alloc.vec.Vec Str :=
      ⟨self.dependencies.val ++ self.option_dependencies.val,
        by simpa using hroom⟩
    have ext : alloc.vec.Vec.extend_from_slice alloc.string.CloneString
        self.dependencies self.option_dependencies = .ok out :=
      alloc.vec.Vec.extend_from_slice_of_identity
        (v := self.dependencies) (out := out) (s := self.option_dependencies)
        (fun x _ => AuthzProof.textClone x) hroom rfl
    refine ⟨out, ?_, rfl⟩
    simp [alloc.vec.Vec.deref, ext]

theorem direct_imports_exact (self : descriptor.schema.File) (options : Bool)
    (room : self.dependencies.val.length +
      (if options then self.option_dependencies.val.length else 0) <
      UScalarTy.Usize.size)
    (out : alloc.vec.Vec Str) :
    descriptor.schema.imports.File.direct_imports self options = .ok out ↔
      DirectImportsMeaning self options out := by
  obtain ⟨actual, eq, spec⟩ := direct_imports_total self options room
  rw [eq, Result.ok.injEq]
  constructor
  · intro same; exact same ▸ spec
  · intro other
    unfold DirectImportsMeaning at spec other
    exact Slice.val_inj (spec.trans other.symm)

-- ---------------------------------------------------------------------------
-- `check_metamodel_names`: membership of the thirteen required declarations.

abbrev metamodelFileDescriptorSet : Str :=
  Str.ofBytes [70, 105, 108, 101, 68, 101, 115, 99, 114, 105, 112, 116, 111, 114, 83, 101, 116]
abbrev metamodelFileDescriptorProto : Str :=
  Str.ofBytes [70, 105, 108, 101, 68, 101, 115, 99, 114, 105, 112, 116, 111, 114, 80, 114, 111, 116, 111]
abbrev metamodelDescriptorProto : Str :=
  Str.ofBytes [68, 101, 115, 99, 114, 105, 112, 116, 111, 114, 80, 114, 111, 116, 111]
abbrev metamodelFieldDescriptorProto : Str :=
  Str.ofBytes [70, 105, 101, 108, 100, 68, 101, 115, 99, 114, 105, 112, 116, 111, 114, 80, 114, 111, 116, 111]
abbrev metamodelFeatureSet : Str :=
  Str.ofBytes [70, 101, 97, 116, 117, 114, 101, 83, 101, 116]
abbrev metamodelFileOptions : Str :=
  Str.ofBytes [70, 105, 108, 101, 79, 112, 116, 105, 111, 110, 115]
abbrev metamodelMessageOptions : Str :=
  Str.ofBytes [77, 101, 115, 115, 97, 103, 101, 79, 112, 116, 105, 111, 110, 115]
abbrev metamodelFieldOptions : Str :=
  Str.ofBytes [70, 105, 101, 108, 100, 79, 112, 116, 105, 111, 110, 115]
abbrev metamodelOneofOptions : Str :=
  Str.ofBytes [79, 110, 101, 111, 102, 79, 112, 116, 105, 111, 110, 115]
abbrev metamodelEnumOptions : Str :=
  Str.ofBytes [69, 110, 117, 109, 79, 112, 116, 105, 111, 110, 115]
abbrev metamodelEnumValueOptions : Str :=
  Str.ofBytes [69, 110, 117, 109, 86, 97, 108, 117, 101, 79, 112, 116, 105, 111, 110, 115]
abbrev metamodelServiceOptions : Str :=
  Str.ofBytes [83, 101, 114, 118, 105, 99, 101, 79, 112, 116, 105, 111, 110, 115]
abbrev metamodelMethodOptions : Str :=
  Str.ofBytes [77, 101, 116, 104, 111, 100, 79, 112, 116, 105, 111, 110, 115]

def MetamodelNamesPresent (names : Slice Str) : Prop :=
  metamodelFileDescriptorSet ∈ names.val ∧
  metamodelFileDescriptorProto ∈ names.val ∧
  metamodelDescriptorProto ∈ names.val ∧
  metamodelFieldDescriptorProto ∈ names.val ∧
  metamodelFeatureSet ∈ names.val ∧
  metamodelFileOptions ∈ names.val ∧
  metamodelMessageOptions ∈ names.val ∧
  metamodelFieldOptions ∈ names.val ∧
  metamodelOneofOptions ∈ names.val ∧
  metamodelEnumOptions ∈ names.val ∧
  metamodelEnumValueOptions ∈ names.val ∧
  metamodelServiceOptions ∈ names.val ∧
  metamodelMethodOptions ∈ names.val

instance metamodelNamesPresentDecidable (names : Slice Str) :
    Decidable (MetamodelNamesPresent names) := by
  unfold MetamodelNamesPresent
  infer_instance

def CheckMetamodelNamesMeaning (names : Slice Str)
    (result : Answer Unit) : Prop :=
  (result = .Ok () ∧ MetamodelNamesPresent names) ∨
    (result = .Err .InvalidMetamodel ∧ ¬ MetamodelNamesPresent names)

theorem check_metamodel_names_decide (names : Slice Str) :
    descriptor.schema.files.check_metamodel_names names =
      .ok (if MetamodelNamesPresent names then .Ok () else .Err .InvalidMetamodel) := by
  unfold descriptor.schema.files.check_metamodel_names
  simp only [alloc.string.String.from_str, containsString, bind_ok]
  unfold MetamodelNamesPresent
  by_cases h1 : metamodelFileDescriptorSet ∈ names.val
  · simp [h1]
    by_cases h2 : metamodelFileDescriptorProto ∈ names.val
    · simp [h2]
      by_cases h3 : metamodelDescriptorProto ∈ names.val
      · simp [h3]
        by_cases h4 : metamodelFieldDescriptorProto ∈ names.val
        · simp [h4]
          by_cases h5 : metamodelFeatureSet ∈ names.val
          · simp [h5]
            by_cases h6 : metamodelFileOptions ∈ names.val
            · simp [h6]
              by_cases h7 : metamodelMessageOptions ∈ names.val
              · simp [h7]
                by_cases h8 : metamodelFieldOptions ∈ names.val
                · simp [h8]
                  by_cases h9 : metamodelOneofOptions ∈ names.val
                  · simp [h9]
                    by_cases h10 : metamodelEnumOptions ∈ names.val
                    · simp [h10]
                      by_cases h11 : metamodelEnumValueOptions ∈ names.val
                      · simp [h11]
                        by_cases h12 : metamodelServiceOptions ∈ names.val
                        · simp [h12]
                          by_cases h13 : metamodelMethodOptions ∈ names.val
                          · simp [h13]
                          · simp [h13]
                        · simp [h12]
                      · simp [h11]
                    · simp [h10]
                  · simp [h9]
                · simp [h8]
              · simp [h7]
            · simp [h6]
          · simp [h5]
        · simp [h4]
      · simp [h3]
    · simp [h2]
  · simp [h1]

theorem check_metamodel_names_total (names : Slice Str) :
    ∃ result, descriptor.schema.files.check_metamodel_names names = .ok result ∧
      CheckMetamodelNamesMeaning names result := by
  rw [check_metamodel_names_decide]
  by_cases hp : MetamodelNamesPresent names
  · refine ⟨.Ok (), ?_, Or.inl ⟨rfl, hp⟩⟩
    simp [hp]
  · refine ⟨.Err .InvalidMetamodel, ?_, Or.inr ⟨rfl, hp⟩⟩
    simp [hp]

theorem check_metamodel_names_exact (names : Slice Str)
    (result : Answer Unit) :
    descriptor.schema.files.check_metamodel_names names = .ok result ↔
      CheckMetamodelNamesMeaning names result := by
  rw [check_metamodel_names_decide]
  by_cases hp : MetamodelNamesPresent names
  · simp only [hp, ite_true]
    constructor
    · intro heq
      have hres : result = .Ok () := (Result.ok.inj heq).symm
      subst hres
      exact Or.inl ⟨rfl, hp⟩
    · rintro (⟨rfl, _⟩ | ⟨_, hnp⟩)
      · rfl
      · exact (hnp hp).elim
  · simp only [hp, ite_false]
    constructor
    · intro heq
      have hres : result = .Err .InvalidMetamodel := (Result.ok.inj heq).symm
      subst hres
      exact Or.inr ⟨rfl, hp⟩
    · rintro (⟨rfl, hpres⟩ | ⟨rfl, _⟩)
      · exact (hp hpres).elim
      · rfl

theorem check_metamodel_names_refusal_iff (names : Slice Str) :
    descriptor.schema.files.check_metamodel_names names =
      .ok (.Err .InvalidMetamodel) ↔ ¬ MetamodelNamesPresent names := by
  constructor
  · intro h
    have := (check_metamodel_names_exact names (.Err .InvalidMetamodel)).mp h
    rcases this with ⟨hok, _⟩ | ⟨_, hmissing⟩
    · cases hok
    · exact hmissing
  · intro hmissing
    exact (check_metamodel_names_exact names (.Err .InvalidMetamodel)).mpr
      (Or.inr ⟨rfl, hmissing⟩)

end AuthzProof.SchemaDecodeFilesImportsExact
