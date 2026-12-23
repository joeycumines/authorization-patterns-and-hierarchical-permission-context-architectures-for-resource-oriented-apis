module
public import AuthzProof.ContextJsonTrip

/-! §4.4. A response travels as protobuf bytes or as ProtoJSON text. Whatever
    holds of a delivered response holds under either. -/

@[expose] public section
open Aeneas.Bounded authz
open alloc.vec (Vec)
set_option linter.deprecated.syntax false
set_option autoImplicit false

namespace AuthzProof.ContextWire
open Triple

inductive Encoding where
  | binary
  | json

/-- The crate's encoder for a response. -/
def Encoding.write : Encoding → context.Response → Result (Vec Std.U8)
  | .binary => context.codec.Response.encode_protobuf
  | .json => context.codec.Response.encode_protojson

/-- The crate's decoder for a response. -/
def Encoding.read : Encoding → Slice Std.U8 → Result (Answer context.Response)
  | .binary => context.codec.Response.decode_protobuf
  | .json => context.codec.Response.decode_protojson

theorem read_total (e : Encoding) (input : Slice Std.U8) : ∃ answer, e.read input = .ok answer := by
  cases e with
  | binary => obtain ⟨r, run, _⟩ := response_total input; exact ⟨r, run⟩
  | json => obtain ⟨r, run, _⟩ := ContextJson.response_json_total input; exact ⟨r, run⟩

/-- What is written in an encoding is read back in it. -/
theorem written_read (e : Encoding) {r : context.Response} (ok : ResponseSendable r) {out : Vec Std.U8} (sent : e.write r = .ok out)
    (total : out.val.length ≤ 4194304) : e.read out = .ok (.Ok {r with discarded := ⟨0, by decide⟩}) := by
  cases e with
  | binary => exact response_trip ok sent total
  | json => exact ContextJson.response_json_trip ok sent total

end AuthzProof.ContextWire
