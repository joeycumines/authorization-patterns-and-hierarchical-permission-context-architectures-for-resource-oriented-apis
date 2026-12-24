module
public import AuthzProof.NameTables

/-! §4.2. The messages that mark a file as protobuf's own descriptor file. -/

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.MetamodelNames
open NameTables (Numbers spellings)

abbrev Answer (α : Type) := core.result.Result α descriptor.RegistrationError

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

/-- A search tells whether a name is there. -/
theorem listed {t} {names : List Str} (h : Numbers t (spellings id names)) (key : Slice Std.U8) (name : Str) (same : name.bytes.val = key.val) :
    ∃ r, descriptor.schema.table.Table.find t key = .ok r ∧ core.option.Option.is_some r = decide (name ∈ names) := by
  obtain ⟨r, run, some_, none_⟩ := Table.find_total h.1 key
  rw [h.2] at some_ none_
  refine ⟨r, run, ?_⟩
  cases r with
  | none =>
    refine (decide_eq_false fun m => none_ rfl ?_).symm
    rw [← same]; exact List.mem_map.mpr ⟨name, m, rfl⟩
  | some i =>
    obtain ⟨n, m, e⟩ := List.mem_map.mp (List.mem_of_getElem? (some_ i rfl))
    refine (decide_eq_true ?_).symm
    rw [NameTables.spelled_alike (same.trans e.symm)]; exact m

/-- One search and what follows it. -/
theorem searched {t} {names : List Str} (h : Numbers t (spellings id names)) (key : Slice Std.U8) (name : Str) (same : name.bytes.val = key.val)
    {rest : Result Bool} {p : Prop} [Decidable p] (e : rest = .ok (decide p)) :
    (descriptor.schema.table.Table.find t key >>= fun o => if core.option.Option.is_some o then rest else .ok false) =
      .ok (decide (name ∈ names ∧ p)) := by
  obtain ⟨r, run, is⟩ := listed h key name same
  rw [run, bind_ok, is, e]
  by_cases m : name ∈ names <;> simp [m]

theorem describes_exact {t} {names : Slice Str} (h : Numbers t (spellings id names.val)) :
    descriptor.schema.files.describes_descriptors t = .ok (decide (MetamodelNamesPresent names)) := by
  unfold descriptor.schema.files.describes_descriptors MetamodelNamesPresent
  iterate 12 refine searched h _ _ rfl ?_
  obtain ⟨r, run, is⟩ := listed h _ metamodelMethodOptions rfl
  exact (congrArg (· >>= fun o => Result.ok (core.option.Option.is_some o)) run).trans (congrArg Result.ok is)

end AuthzProof.MetamodelNames
