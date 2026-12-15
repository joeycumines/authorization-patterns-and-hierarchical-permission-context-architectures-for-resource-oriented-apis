module
public import AuthzProof.Json

/-! ProtoJSON application request decoder laws (§§4.1, 4.4). Proves exact
    error mapping from JSON ingress errors, pre-decode physical size and
    UTF-8 refusal, and exercises direct kernel reductions (`rfl` and `#reduce`)
    on integer parsing, base64 decoding, RFC 3339 timestamps, and durations. -/

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.ProtoJson

inductive MappedError : json.Error → request.DecodeError → Prop
  | tooLarge : MappedError .TooLarge .TooLarge
  | tooManyItems : MappedError .TooManyItems .TooManyItems
  | invalidUtf8 : MappedError .InvalidUtf8 .InvalidUtf8
  | malformed {e : json.Error}
      (h : e ≠ .TooLarge ∧ e ≠ .TooManyItems ∧ e ≠ .InvalidUtf8) :
      MappedError e .Malformed

theorem MappedError.unique {e a b} (ha : MappedError e a) (hb : MappedError e b) : a = b := by
  cases ha <;> cases hb <;> first
    | rfl
    | (exfalso; rename_i h; exact h.1 rfl)
    | (exfalso; rename_i h; exact h.2.1 rfl)
    | (exfalso; rename_i h; exact h.2.2 rfl)

theorem map_json_error_total (e : json.Error) :
    ∃ r, request.json.map_json_error e = .ok r ∧ MappedError e r := by
  cases e <;>
    first
    | exact ⟨.TooLarge, rfl, .tooLarge⟩
    | exact ⟨.TooManyItems, rfl, .tooManyItems⟩
    | exact ⟨.InvalidUtf8, rfl, .invalidUtf8⟩
    | exact ⟨.Malformed, rfl, .malformed ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩⟩

theorem map_json_error_iff (e : json.Error) (r : request.DecodeError) :
    request.json.map_json_error e = .ok r ↔ MappedError e r := by
  obtain ⟨actual, eq, spec⟩ := map_json_error_total e
  rw [eq, Result.ok.injEq]
  exact ⟨fun same => same ▸ spec, spec.unique⟩

theorem decode_oversized (schema : descriptor.schema.Schema) (method : descriptor.Method)
    (bytes : Slice Std.U8) (big : 4194304 < bytes.val.length) :
    request.json.decode schema method bytes = .ok (.Err .TooLarge) := by
  unfold request.json.decode
  rw [AuthzProof.Json.parse_oversized bytes false big]
  rfl

theorem decode_invalid_utf8 (schema : descriptor.schema.Schema) (method : descriptor.Method)
    (bytes : Slice Std.U8) (small : bytes.val.length ≤ 4194304)
    (bad : ¬ Utf8Valid bytes.val) :
    request.json.decode schema method bytes = .ok (.Err .InvalidUtf8) := by
  unfold request.json.decode
  rw [AuthzProof.Json.parse_invalid_utf8 bytes false small bad]
  rfl

section Closed

set_option maxRecDepth 8192

private theorem parse_integer_reduce :
    -- Positive signed 32-bit "42"
    request.json.parse_integer (Str.ofBytes [52, 50]).bytes ⟨32, by decide⟩ false =
      .ok (.Ok ⟨42, by decide⟩) ∧
    -- Scientific notation integer "1e2" -> 100
    request.json.parse_integer (Str.ofBytes [49, 101, 50]).bytes ⟨32, by decide⟩ true =
      .ok (.Ok ⟨100, by decide⟩) ∧
    -- Fractional zero "7.00" -> 7
    request.json.parse_integer (Str.ofBytes [55, 46, 48, 48]).bytes ⟨64, by decide⟩ false =
      .ok (.Ok ⟨7, by decide⟩) ∧
    -- Negative signed 32-bit "-1" -> 2^32 - 1 (u32 two's complement in u64)
    request.json.parse_integer (Str.ofBytes [45, 49]).bytes ⟨32, by decide⟩ false =
      .ok (.Ok ⟨4294967295, by decide⟩) ∧
    -- Non-integer fraction "1.5" rejected
    request.json.parse_integer (Str.ofBytes [49, 46, 53]).bytes ⟨32, by decide⟩ false =
      .ok (.Err .Malformed) ∧
    -- Negative value for unsigned "-1" rejected
    request.json.parse_integer (Str.ofBytes [45, 49]).bytes ⟨32, by decide⟩ true =
      .ok (.Err .Malformed) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem decode_base64_reduce :
    -- "aGk=" -> "hi" ([104, 105])
    request.json.decode_base64 (Str.ofBytes [97, 71, 107, 61]).bytes =
      .ok (.Ok ⟨[⟨104, by decide⟩, ⟨105, by decide⟩], by decide⟩) ∧
    -- Unpadded "aGk" -> "hi"
    request.json.decode_base64 (Str.ofBytes [97, 71, 107]).bytes =
      .ok (.Ok ⟨[⟨104, by decide⟩, ⟨105, by decide⟩], by decide⟩) ∧
    -- Invalid base64 char "aG!=" rejected
    request.json.decode_base64 (Str.ofBytes [97, 71, 33, 61]).bytes =
      .ok (.Err .Malformed) :=
  ⟨rfl, rfl, rfl⟩

private theorem parse_duration_malformed_reduce :
    -- "1.5" -> missing trailing 's' rejected before integer cast
    request.json.parse_duration (Str.ofBytes [49, 46, 53]).bytes =
      .ok (.Err .Malformed) ∧
    -- "s" -> too short rejected
    request.json.parse_duration (Str.ofBytes [115]).bytes =
      .ok (.Err .Malformed) :=
  ⟨rfl, rfl⟩

#reduce request.json.parse_integer (Str.ofBytes [49, 101, 50]).bytes ⟨32, by decide⟩ true
#reduce request.json.decode_base64 (Str.ofBytes [97, 71, 107, 61]).bytes
#reduce request.json.parse_timestamp (Str.ofBytes [49, 57, 55, 48, 45, 48, 49, 45, 48, 49, 84, 48, 48, 58, 48, 48, 58, 48, 48, 90]).bytes
#reduce request.json.parse_timestamp (Str.ofBytes [49, 57, 55, 48, 45, 48, 49, 45, 48, 49, 84, 48, 49, 58, 48, 48, 58, 48, 48, 46, 53, 90]).bytes
#reduce request.json.parse_timestamp (Str.ofBytes [49, 57, 55, 48, 45, 49, 51, 45, 48, 49, 84, 48, 48, 58, 48, 48, 58, 48, 48, 90]).bytes
#reduce request.json.parse_duration (Str.ofBytes [49, 46, 53, 115]).bytes

end Closed

#print axioms map_json_error_total
#print axioms map_json_error_iff
#print axioms decode_oversized
#print axioms decode_invalid_utf8
#print axioms parse_integer_reduce
#print axioms decode_base64_reduce
#print axioms parse_duration_malformed_reduce

end AuthzProof.ProtoJson
