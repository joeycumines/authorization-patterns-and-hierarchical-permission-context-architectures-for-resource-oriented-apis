module
public import AuthzProof.SchemaDecodeExact

/-!
# Exact semantics of descriptor schema files/imports helpers

Partial exactness layer (warning-free, no placeholders) for the schema
files/imports pipeline.  It reuses the fully proved `File.read` relation from
`AuthzProof.SchemaDecodeExact` and adds exact laws for:

* `descriptor.schema.files.File.read` (re-exported totality/exactness);
* `descriptor.schema.files.resolved_all` and `File.ready` (re-exported);
* `descriptor.schema.files.check_metamodel_names`;
* `descriptor.schema.imports.File.direct_imports`.

The development uses only constructive definitions and kernel-checked proofs.
Remaining functions of the files/imports layer are recorded in the handback.
-/

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaDecodeFilesImportsExact

abbrev Answer (α : Type) := core.result.Result α descriptor.RegistrationError

-- ---------------------------------------------------------------------------
-- Re-exported exact laws for `File.read` (proved in SchemaDecodeExact).

theorem files_file_read_total (r : descriptor.record.Record)
    (cap : AuthzProof.SchemaDecodeExact.importWeight r.fields.val <
      UScalarTy.Usize.size)
    (room : AuthzProof.ClientGatewayLaws.RecordMerged.allBytes r.fields.val <
      UScalarTy.Usize.size) :
    ∃ result, descriptor.schema.files.File.read r = .ok result ∧
      AuthzProof.SchemaDecodeExact.FileMeaning r result :=
  AuthzProof.SchemaDecodeExact.file_read_total r cap room

theorem files_file_read_exact (r : descriptor.record.Record)
    (cap : AuthzProof.SchemaDecodeExact.importWeight r.fields.val <
      UScalarTy.Usize.size)
    (room : AuthzProof.ClientGatewayLaws.RecordMerged.allBytes r.fields.val <
      UScalarTy.Usize.size)
    (result : Answer descriptor.schema.File) :
    descriptor.schema.files.File.read r = .ok result ↔
      AuthzProof.SchemaDecodeExact.FileMeaning r result :=
  AuthzProof.SchemaDecodeExact.file_read_exact r cap room result

-- ---------------------------------------------------------------------------
-- Re-exported exact laws for `resolved_all` and `File.ready`.

theorem files_resolved_all_total (dependencies resolved : Slice name.Text) :
    ∃ b, descriptor.schema.files.resolved_all dependencies resolved = .ok b ∧
      (b = true ↔ AuthzProof.CatalogInterpret.ResolvedAll dependencies resolved) :=
  AuthzProof.CatalogInterpret.resolved_all_exact dependencies resolved

theorem files_file_ready_total (file : descriptor.schema.File)
    (resolved : Slice name.Text) :
    ∃ b, descriptor.schema.files.File.ready file resolved = .ok b ∧
      (b = true ↔ AuthzProof.CatalogInterpret.FileReady file resolved) :=
  AuthzProof.CatalogInterpret.file_ready_exact file resolved

-- ---------------------------------------------------------------------------
-- `direct_imports`: copied dependencies followed by option dependencies iff
-- the `options` flag is set.

def DirectImportsMeaning (self : descriptor.schema.File) (options : Bool)
    (out : alloc.vec.Vec name.Text) : Prop :=
  out.val = self.dependencies.val ++
    (if options then self.option_dependencies.val else [])

theorem direct_imports_total (self : descriptor.schema.File) (options : Bool)
    (room : self.dependencies.val.length +
      (if options then self.option_dependencies.val.length else 0) <
      UScalarTy.Usize.size) :
    ∃ out, descriptor.schema.imports.File.direct_imports self options = .ok out ∧
      DirectImportsMeaning self options out := by
  have copy : alloc.vec.CloneVec.clone name.Text.Insts.CoreCloneClone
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
    let out : alloc.vec.Vec name.Text :=
      ⟨self.dependencies.val ++ self.option_dependencies.val,
        by simpa using hroom⟩
    have ext : alloc.vec.Vec.extend_from_slice name.Text.Insts.CoreCloneClone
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
    (out : alloc.vec.Vec name.Text) :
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

abbrev metamodelFileDescriptorSet : name.Text :=
  (Str.ofBytes [70, 105, 108, 101, 68, 101, 115, 99, 114, 105, 112, 116, 111, 114, 83, 101, 116]).bytes
abbrev metamodelFileDescriptorProto : name.Text :=
  (Str.ofBytes [70, 105, 108, 101, 68, 101, 115, 99, 114, 105, 112, 116, 111, 114, 80, 114, 111, 116, 111]).bytes
abbrev metamodelDescriptorProto : name.Text :=
  (Str.ofBytes [68, 101, 115, 99, 114, 105, 112, 116, 111, 114, 80, 114, 111, 116, 111]).bytes
abbrev metamodelFieldDescriptorProto : name.Text :=
  (Str.ofBytes [70, 105, 101, 108, 100, 68, 101, 115, 99, 114, 105, 112, 116, 111, 114, 80, 114, 111, 116, 111]).bytes
abbrev metamodelFeatureSet : name.Text :=
  (Str.ofBytes [70, 101, 97, 116, 117, 114, 101, 83, 101, 116]).bytes
abbrev metamodelFileOptions : name.Text :=
  (Str.ofBytes [70, 105, 108, 101, 79, 112, 116, 105, 111, 110, 115]).bytes
abbrev metamodelMessageOptions : name.Text :=
  (Str.ofBytes [77, 101, 115, 115, 97, 103, 101, 79, 112, 116, 105, 111, 110, 115]).bytes
abbrev metamodelFieldOptions : name.Text :=
  (Str.ofBytes [70, 105, 101, 108, 100, 79, 112, 116, 105, 111, 110, 115]).bytes
abbrev metamodelOneofOptions : name.Text :=
  (Str.ofBytes [79, 110, 101, 111, 102, 79, 112, 116, 105, 111, 110, 115]).bytes
abbrev metamodelEnumOptions : name.Text :=
  (Str.ofBytes [69, 110, 117, 109, 79, 112, 116, 105, 111, 110, 115]).bytes
abbrev metamodelEnumValueOptions : name.Text :=
  (Str.ofBytes [69, 110, 117, 109, 86, 97, 108, 117, 101, 79, 112, 116, 105, 111, 110, 115]).bytes
abbrev metamodelServiceOptions : name.Text :=
  (Str.ofBytes [83, 101, 114, 118, 105, 99, 101, 79, 112, 116, 105, 111, 110, 115]).bytes
abbrev metamodelMethodOptions : name.Text :=
  (Str.ofBytes [77, 101, 116, 104, 111, 100, 79, 112, 116, 105, 111, 110, 115]).bytes

def MetamodelNamesPresent (names : Slice name.Text) : Prop :=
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

instance metamodelNamesPresentDecidable (names : Slice name.Text) :
    Decidable (MetamodelNamesPresent names) := by
  unfold MetamodelNamesPresent
  infer_instance

def CheckMetamodelNamesMeaning (names : Slice name.Text)
    (result : Answer Unit) : Prop :=
  (result = .Ok () ∧ MetamodelNamesPresent names) ∨
    (result = .Err .InvalidMetamodel ∧ ¬ MetamodelNamesPresent names)

private theorem schema_contains_decide (names : Slice name.Text) (target : name.Text) :
    descriptor.schema.contains names target =
      .ok (decide (target ∈ names.val)) := by
  obtain ⟨b, eq, spec⟩ := AuthzProof.CatalogInterpret.schema_contains_exact names target
  rw [eq]
  by_cases h : target ∈ names.val
  · have hb : b = true := spec.mpr h
    simp [h, hb]
  · have hb : b = false := by
      cases b with
      | false => rfl
      | true => exact (h (spec.mp rfl)).elim
    simp [h, hb]

theorem check_metamodel_names_decide (names : Slice name.Text) :
    descriptor.schema.files.check_metamodel_names names =
      .ok (if MetamodelNamesPresent names then .Ok () else .Err .InvalidMetamodel) := by
  unfold descriptor.schema.files.check_metamodel_names
  simp only [AuthzProof.textFrom, schema_contains_decide, bind_ok]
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

theorem check_metamodel_names_total (names : Slice name.Text) :
    ∃ result, descriptor.schema.files.check_metamodel_names names = .ok result ∧
      CheckMetamodelNamesMeaning names result := by
  rw [check_metamodel_names_decide]
  by_cases hp : MetamodelNamesPresent names
  · refine ⟨.Ok (), ?_, Or.inl ⟨rfl, hp⟩⟩
    simp [hp]
  · refine ⟨.Err .InvalidMetamodel, ?_, Or.inr ⟨rfl, hp⟩⟩
    simp [hp]

theorem check_metamodel_names_exact (names : Slice name.Text)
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

theorem check_metamodel_names_refusal_iff (names : Slice name.Text) :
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
