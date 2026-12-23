module
public import AuthzProof.Triple
public import AuthzProof.ProtoJsonColumns

/-! The two types that hold dynamic members, `Struct` and `ListValue`, and the arm of
    a `Value` that each kind of JSON selects. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do

set_option linter.deprecated.syntax false

namespace AuthzProof.ProtoJson
open Triple

inductive ContainerKind
  | struct
  | list

def ContainerKind.fullName : ContainerKind → Str
  | .struct => Str.ofBytes [103, 111, 111, 103, 108, 101, 46, 112, 114, 111, 116, 111, 98, 117, 102, 46,
      83, 116, 114, 117, 99, 116]
  | .list => Str.ofBytes [103, 111, 111, 103, 108, 101, 46, 112, 114, 111, 116, 111, 98, 117, 102, 46,
      76, 105, 115, 116, 86, 97, 108, 117, 101]

/-- A dynamic protobuf `Value` records the arm selected by the outer JSON kind. -/
inductive ValueArm : json.Value → Str → Prop
  | null : ValueArm .Null (Str.ofBytes [110, 117, 108, 108, 95, 118, 97, 108, 117, 101])
  | bool (b) : ValueArm (.Bool b) (Str.ofBytes [98, 111, 111, 108, 95, 118, 97, 108, 117, 101])
  | number (raw) :
      ValueArm (.Number raw) (Str.ofBytes [110, 117, 109, 98, 101, 114, 95, 118, 97, 108, 117, 101])
  | string (text) :
      ValueArm (.String text) (Str.ofBytes [115, 116, 114, 105, 110, 103, 95, 118, 97, 108, 117, 101])
  | list (items) :
      ValueArm (.Array items) (Str.ofBytes [108, 105, 115, 116, 95, 118, 97, 108, 117, 101])
  | struct (entries) :
      ValueArm (.Object entries) (Str.ofBytes [115, 116, 114, 117, 99, 116, 95, 118, 97, 108, 117, 101])

theorem value_arm_iff (v : json.Value) (name : Str) :
    request.json.value_arm_name v = .ok name ↔ ValueArm v name := by
  constructor
  · intro run
    cases v <;> cases run <;> constructor
  · intro rule
    cases rule <;> rfl

end AuthzProof.ProtoJson
