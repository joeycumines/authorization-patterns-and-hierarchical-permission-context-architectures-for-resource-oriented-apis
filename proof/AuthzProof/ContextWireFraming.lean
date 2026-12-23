module
public import AuthzProof.Context
public import AuthzProof.Frame
public import AuthzProof.RawJsonBody

/-! The physical readers for permission-context messages (§§4.1, 4.4).
    Framing is checked before field interpretation. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
set_option linter.deprecated.syntax false

namespace AuthzProof.ContextWire
open Triple

abbrev Bytes := List Std.U8
abbrev Answer (α : Type) := core.result.Result α context.ContextError
abbrev ByteVectors := alloc.vec.Vec (alloc.vec.Vec Std.U8)

def Framed (bytes : Bytes) (fields : alloc.vec.Vec wire.Field) : Prop :=
  Frame.Meaning .Message bytes (.Ok fields)

theorem frame_total (input : Slice Std.U8) :
    ∃ r, wire.decode input .Message = .ok r ∧
      ∀ fs, r = .Ok fs ↔ Framed input.val fs := by
  obtain ⟨r, eq, _⟩ := Frame.total input .Message
  refine ⟨r, eq, fun fs => ?_⟩
  rw [Framed, ← Frame.exact_result input .Message, eq, Result.ok.injEq]

theorem framing_refusal (input : Slice Std.U8) :
    (∃ err, wire.decode input .Message = .ok (.Err err)) ↔
      ¬ ∃ fields, Framed input.val fields := by
  obtain ⟨r, eq, know⟩ := frame_total input
  constructor
  · rintro ⟨err, failed⟩ ⟨fields, read⟩
    have decoded := eq.trans (congrArg Result.ok ((know fields).mpr read))
    cases failed.symm.trans decoded
  · intro none
    cases r with
    | Ok fs => exact (none ⟨fs, (know fs).mp rfl⟩).elim
    | Err err => exact ⟨err, eq⟩

private theorem within (input : Slice Std.U8) (size : input.val.length ≤ 4194304) :
   ¬ input.len > (⟨4194304, by decide⟩ : Std.Usize) := by
  change ¬4194304 < input.len.val
  rw [input.len_val]
  omega

theorem query_bad_frame (input : Slice Std.U8) (size : input.val.length ≤ 4194304)
    (bad : ¬ ∃ fields, Framed input.val fields) :
    context.codec.Query.decode_protobuf input = .ok (.Err .MalformedWire) := by
  obtain ⟨err, eq⟩ := (framing_refusal input).mpr bad
  simp only [context.codec.Query.decode_protobuf, within input size, ↓reduceIte, context.codec.message_fields, eq, bind_ok]
  rfl

theorem response_bad_frame (input : Slice Std.U8) (size : input.val.length ≤ 4194304)
    (bad : ¬ ∃ fields, Framed input.val fields) :
    context.codec.Response.decode_protobuf input = .ok (.Err .MalformedWire) := by
  obtain ⟨err, eq⟩ := (framing_refusal input).mpr bad
  simp only [context.codec.Response.decode_protobuf, within input size, ↓reduceIte, context.codec.message_fields, eq, bind_ok]
  rfl

theorem query_bad_json (input : Slice Std.U8) (size : input.val.length ≤ 4194304)
    (bad : ¬ ∃ doc, JsonRules.Reads (JsonRules.arrayLimit true) input.val doc) :
    context.codec.Query.decode_protojson input = .ok (.Err .MalformedWire) := by
  obtain ⟨err, eq⟩ := (JsonRules.parse_refuses_iff input true).mpr bad
  simp [context.codec.Query.decode_protojson, within input size, eq]

theorem response_bad_json (input : Slice Std.U8) (size : input.val.length ≤ 4194304)
    (bad : ¬ ∃ doc, JsonRules.Reads (JsonRules.arrayLimit true) input.val doc) :
    context.codec.Response.decode_protojson input = .ok (.Err .MalformedWire) := by
  obtain ⟨err, eq⟩ := (JsonRules.parse_refuses_iff input true).mpr bad
  simp [context.codec.Response.decode_protojson, within input size, eq]

end AuthzProof.ContextWire
