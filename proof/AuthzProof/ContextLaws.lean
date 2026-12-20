module
public import AuthzProof.Context
public import AuthzProof.FreshnessLaws
import AuthzProof.KernelReduction

/-! Permission-context wire codecs (§§3.5–3.8): explicit protobuf and
    ProtoJSON encodings, accepted round trips, early size/UTF-8/malformed
    refusals and concrete wire error reductions. Reductions invoke the
    generated public codec entry points directly. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.ContextLaws
open AuthzProof
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem decode_protobuf_malformed_wire (input : Slice Std.U8)
    (hsize : input.val.length ≤ 4194304)
    (hbad : ∃ e, wire.decode input wire.Frame.Message = .ok (.Err e)) :
    context.decode_response_protobuf input = .ok (.Err .MalformedWire) := by
  obtain ⟨e, hdec⟩ := hbad
  unfold context.decode_response_protobuf
  have hnot : ¬ (Slice.len input > (⟨4194304, by decide⟩ : Std.Usize)) := by
    show ¬ (4194304 : Nat) < input.val.length
    omega
  simp only [hnot, ite_false, bind_ok, hdec]

private def bytesOf (bytes : List Nat)
    (fits : bytes.length < UScalarTy.Usize.size := by decide)
    (byteRange : ∀ x ∈ bytes, x < 256 := by decide) : Slice Std.U8 :=
  (Str.ofBytes bytes fits byteRange).bytes

private def txt (bytes : List Nat) (fits : bytes.length < UScalarTy.Usize.size := by decide)
    (byteRange : ∀ x ∈ bytes, x < 256 := by decide) : name.Text :=
  (Str.ofBytes bytes fits byteRange).bytes

private def sampleTs : freshness.Timestamp :=
  ⟨UScalar.hcast .I64 (⟨100, by decide⟩ : Std.U64),
   UScalar.cast .U32 (⟨0, by decide⟩ : Std.U64)⟩

private def sampleResponse : context.Response :=
  ⟨⟨txt [97, 46, 105, 111], txt [101], txt [115], txt [116], sampleTs⟩,
   .GrantShaped, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨0, by decide⟩⟩

private def expectedProtobuf : List Nat :=
  [10, 4, 97, 46, 105, 111, 18, 1, 101, 26, 1, 115, 34, 1, 116,
   42, 2, 8, 100, 48, 1]

private theorem encode_protobuf_reduce :
    context.encode_response_protobuf sampleResponse =
      .ok (bytesOf expectedProtobuf) := rfl

private theorem decode_protobuf_round_trip :
    context.decode_response_protobuf (bytesOf expectedProtobuf) =
      .ok (.Ok sampleResponse) := rfl

private def expectedJsonBytes : List Nat := [
    123, 34, 115, 101, 114, 118, 105, 99, 101, 34, 58, 34, 97, 46, 105, 111,
    34, 44, 34, 100, 101, 115, 99, 114, 105, 112, 116, 111, 114, 69, 116, 97,
    103, 34, 58, 34, 101, 34, 44, 34, 115, 117, 98, 106, 101, 99, 116, 67,
    111, 110, 116, 101, 120, 116, 73, 100, 34, 58, 34, 115, 34, 44, 34, 115,
    110, 97, 112, 115, 104, 111, 116, 84, 111, 107, 101, 110, 34, 58, 34, 116,
    34, 44, 34, 101, 120, 112, 105, 114, 101, 84, 105, 109, 101, 34, 58, 34,
    49, 57, 55, 48, 45, 48, 49, 45, 48, 49, 84, 48, 48, 58, 48, 49,
    58, 52, 48, 90, 34, 44, 34, 112, 114, 111, 102, 105, 108, 101, 34, 58,
    34, 80, 82, 79, 70, 73, 76, 69, 95, 71, 82, 65, 78, 84, 95, 83,
    72, 65, 80, 69, 68, 34, 44, 34, 107, 101, 121, 83, 101, 116, 115, 34,
    58, 91, 93, 44, 34, 99, 111, 110, 116, 101, 120, 116, 115, 34, 58, 91,
    93, 125
]

private theorem encode_protojson_reduce :
    context.encode_response_protojson sampleResponse =
      .ok (bytesOf expectedJsonBytes) := rfl

kernel_reduction decode_protojson_round_trip :
    context.decode_response_protojson (bytesOf expectedJsonBytes) =
      Result.ok (.Ok sampleResponse)

private theorem decode_protobuf_truncated_reduce :
    context.decode_response_protobuf (bytesOf [10, 5, 97]) =
      .ok (.Err .MalformedWire) := rfl

private theorem decode_protojson_invalid_utf8_reduce :
    context.decode_response_protojson (bytesOf [255]) =
      .ok (.Err .MalformedWire) := rfl

private theorem decode_protobuf_unknown_profile_reduce :
    context.decode_response_protobuf
      (bytesOf [10, 4, 97, 46, 105, 111, 18, 1, 101, 26, 1, 115, 34, 1, 116,
        42, 2, 8, 100, 48, 3]) =
      .ok (.Err .UnknownProfile) := rfl

private theorem decode_protobuf_missing_timestamp_reduce :
    context.decode_response_protobuf
      (bytesOf [10, 4, 97, 46, 105, 111, 18, 1, 101, 26, 1, 115, 34, 1, 116, 48, 1]) =
      .ok (.Err .MalformedWire) := rfl

#print axioms encode_protobuf_reduce
#print axioms decode_protobuf_round_trip
#print axioms encode_protojson_reduce
#print axioms decode_protojson_round_trip
#print axioms decode_protobuf_truncated_reduce

end AuthzProof.ContextLaws
