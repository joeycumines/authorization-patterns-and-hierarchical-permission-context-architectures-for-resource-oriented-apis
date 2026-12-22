module
public import AuthzProof.Json

/-! Closed reductions at the raw JSON entry point. -/

@[expose] public section
open Aeneas.Bounded authz

namespace AuthzProof.Json

private def duplicateMembers : Slice Std.U8 :=
  (Str.ofBytes [123, 34, 34, 58, 48, 44, 34, 34, 58, 49, 125]).bytes

private def duplicateDocument : json.Document :=
  { nodes := ⟨[
      .Number (Str.ofBytes [48]).bytes,
      .Number (Str.ofBytes [49]).bytes,
      .Object ⟨[(Str.ofBytes [], ⟨0, by decide⟩), (Str.ofBytes [], ⟨1, by decide⟩)], by decide⟩
    ], by decide⟩
    root := ⟨2, by decide⟩ }

/-- Raw parsing preserves both occurrences of the empty name in source order. -/
example : json.parse duplicateMembers false = .ok (.Ok duplicateDocument) := rfl

/-- The sixty-fifth opener is refused before reading its content. -/
example : json.parse (Str.ofBytes (List.replicate 65 91)).bytes true = .ok (.Err .TooDeep) := rfl

#reduce json.parse duplicateMembers false
#reduce json.parse (Str.ofBytes (List.replicate 65 91)).bytes true

end AuthzProof.Json
