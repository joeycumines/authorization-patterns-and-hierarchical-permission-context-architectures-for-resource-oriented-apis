module
public import AuthzProof.ProtoJsonContainers

/-! Well-known-type dispatch uses the full protobuf name. The special JSON
    shapes are confined to those names. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do

set_option linter.deprecated.syntax false

namespace AuthzProof.ProtoJson
open Triple

def TimestampName : Str :=
  Str.ofBytes [103, 111, 111, 103, 108, 101, 46, 112, 114, 111, 116, 111, 98, 117, 102, 46, 84, 105, 109, 101, 115, 116, 97, 109, 112]

def DurationName : Str :=
  Str.ofBytes [103, 111, 111, 103, 108, 101, 46, 112, 114, 111, 116, 111, 98, 117, 102, 46, 68, 117, 114, 97, 116, 105, 111, 110]

def MaskName : Str :=
  Str.ofBytes [103, 111, 111, 103, 108, 101, 46, 112, 114, 111, 116, 111, 98, 117, 102, 46, 70, 105, 101, 108, 100, 77, 97, 115, 107]

def AnyName : Str :=
  Str.ofBytes [103, 111, 111, 103, 108, 101, 46, 112, 114, 111, 116, 111, 98, 117, 102, 46, 65, 110, 121]

def WrapperNames : List Str :=
  [Str.ofBytes [103, 111, 111, 103, 108, 101, 46, 112, 114, 111, 116, 111, 98, 117, 102, 46, 68, 111, 117, 98, 108, 101, 86, 97, 108, 117, 101],
   Str.ofBytes [103, 111, 111, 103, 108, 101, 46, 112, 114, 111, 116, 111, 98, 117, 102, 46, 70, 108, 111, 97, 116, 86, 97, 108, 117, 101],
   Str.ofBytes [103, 111, 111, 103, 108, 101, 46, 112, 114, 111, 116, 111, 98, 117, 102, 46, 73, 110, 116, 54, 52, 86, 97, 108, 117, 101],
   Str.ofBytes [103, 111, 111, 103, 108, 101, 46, 112, 114, 111, 116, 111, 98, 117, 102, 46, 85, 73, 110, 116, 54, 52, 86, 97, 108, 117, 101],
   Str.ofBytes [103, 111, 111, 103, 108, 101, 46, 112, 114, 111, 116, 111, 98, 117, 102, 46, 73, 110, 116, 51, 50, 86, 97, 108, 117, 101],
   Str.ofBytes [103, 111, 111, 103, 108, 101, 46, 112, 114, 111, 116, 111, 98, 117, 102, 46, 85, 73, 110, 116, 51, 50, 86, 97, 108, 117, 101],
   Str.ofBytes [103, 111, 111, 103, 108, 101, 46, 112, 114, 111, 116, 111, 98, 117, 102, 46, 66, 111, 111, 108, 86, 97, 108, 117, 101],
   Str.ofBytes [103, 111, 111, 103, 108, 101, 46, 112, 114, 111, 116, 111, 98, 117, 102, 46, 83, 116, 114, 105, 110, 103, 86, 97, 108, 117, 101],
   Str.ofBytes [103, 111, 111, 103, 108, 101, 46, 112, 114, 111, 116, 111, 98, 117, 102, 46, 66, 121, 116, 101, 115, 86, 97, 108, 117, 101]]

def SpecialNames : List Str :=
  [TimestampName, DurationName, MaskName, AnyName, ValueName,
    ContainerKind.fullName .list, ContainerKind.fullName .struct] ++ WrapperNames

def TaskKind (name : Str) : request.json.Wkt → Prop
  | .Timestamp => name = TimestampName
  | .Duration => name = DurationName
  | .FieldMask => name = MaskName
  | .Wrapper => name ∈ WrapperNames
  | .Any => name = AnyName
  | .Value => name = ValueName
  | .ListValue => name = ContainerKind.fullName .list
  | .Struct => name = ContainerKind.fullName .struct
  | .Ordinary => name ∉ SpecialNames

private theorem wrapper_spec (name : Str) :
    ⦃⌜True⌝⦄ request.json.is_wrapper name ⦃⇓ r => ⌜r = true ↔ name ∈ WrapperNames⌝⦄ := by
  unfold request.json.is_wrapper
  mvcgen <;> simp_all [WrapperNames]

theorem task_kind_spec (name : Str) :
    ⦃⌜True⌝⦄ request.json.classify_wkt name ⦃⇓ r => ⌜TaskKind name r⌝⦄ := by
  unfold request.json.classify_wkt
  mvcgen [wrapper_spec] <;>
    simp_all [TaskKind, SpecialNames, TimestampName, DurationName, MaskName, AnyName,
      ValueName, ContainerKind.fullName]

theorem ordinary_kind_iff (name : Str) :
    request.json.classify_wkt name = .ok .Ordinary ↔ TaskKind name .Ordinary := by
  obtain ⟨kind, run, known⟩ := total (task_kind_spec name) trivial
  rw [run, Result.ok.injEq]
  constructor
  · intro same
    exact same ▸ known
  · intro ordinary
    cases kind <;> simp_all [TaskKind, SpecialNames]

end AuthzProof.ProtoJson
