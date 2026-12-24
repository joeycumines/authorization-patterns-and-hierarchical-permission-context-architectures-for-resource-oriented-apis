module
public import AuthzProof.Json
public import AuthzProof.ProtoJsonPresence
public import AuthzProof.ProtoJsonColumns
public import AuthzProof.ProtoJsonContainers
public import AuthzProof.ProtoJsonScalars

/-! ProtoJSON application request decoder laws (§§4.1, 4.4). Proves exact
    error mapping from JSON ingress errors, pre-decode physical size and
    UTF-8 refusal, and exercises direct kernel reductions (`rfl` and `#reduce`)
    on integer parsing, base64 decoding, RFC 3339 timestamps, and durations. -/

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.ProtoJson

inductive MappedError : json.Error → wire.DecodeError → Prop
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

theorem map_json_error_iff (e : json.Error) (r : wire.DecodeError) :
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

/-- The two refusals that precede any walk over the document. A failed parse
    takes precedence over a missing request type. -/
inductive HeaderRefusal (schema : descriptor.schema.Schema) (method : descriptor.Method) :
    core.result.Result json.Document json.Error → wire.DecodeError → Prop
  | badJson {raw error} (maps : MappedError raw error) :
      HeaderRefusal schema method (.Err raw) error
  | absentType {doc} (missing : ∀ i, ¬ NamedMessage schema method.input i) :
      HeaderRefusal schema method (.Ok doc) .UnknownType

theorem decode_header_refusal {schema : descriptor.schema.Schema} [NameTables.Indexed schema] {method : descriptor.Method}
    {bytes : Slice Std.U8} {parsed : core.result.Result json.Document json.Error}
    (parse : json.parse bytes false = .ok parsed) {error : wire.DecodeError}
    (refusal : HeaderRefusal schema method parsed error) :
    request.json.decode schema method bytes = .ok (.Err error) := by
  unfold request.json.decode
  rw [parse]
  cases refusal with
  | badJson maps =>
    rw [bind_ok]
    dsimp only
    rw [(map_json_error_iff _ _).mpr maps]
    rfl
  | absentType missing =>
    rw [bind_ok]
    dsimp only [alloc.string.String.deref, alloc.string.String.as_str]
    rw [bind_ok, (message_id_iff schema method.input _).mpr (.refused missing)]
    rfl

theorem decode_parse_error_iff {schema : descriptor.schema.Schema} [NameTables.Indexed schema] {method : descriptor.Method}
    {bytes : Slice Std.U8} {raw : json.Error}
    (parse : json.parse bytes false = .ok (.Err raw)) (error : wire.DecodeError) :
    request.json.decode schema method bytes = .ok (.Err error) ↔ MappedError raw error := by
  obtain ⟨actual, _, maps⟩ := map_json_error_total raw
  rw [decode_header_refusal parse (.badJson maps), Result.ok.injEq, core.result.Result.Err.injEq]
  exact ⟨fun same => same ▸ maps, maps.unique⟩

section Closed

set_option maxRecDepth 8192

private theorem parse_integer_reduce :
    -- Positive signed 32-bit "42"
    json.scalar.parse_integer (Str.ofBytes [52, 50]).bytes ⟨32, by decide⟩ false =
      .ok (.Ok ⟨42, by decide⟩) ∧
    -- Scientific notation integer "1e2" -> 100
    json.scalar.parse_integer (Str.ofBytes [49, 101, 50]).bytes ⟨32, by decide⟩ true =
      .ok (.Ok ⟨100, by decide⟩) ∧
    -- Fractional zero "7.00" -> 7
    json.scalar.parse_integer (Str.ofBytes [55, 46, 48, 48]).bytes ⟨64, by decide⟩ false =
      .ok (.Ok ⟨7, by decide⟩) ∧
    -- Negative signed 32-bit "-1" -> 2^32 - 1 (u32 two's complement in u64)
    json.scalar.parse_integer (Str.ofBytes [45, 49]).bytes ⟨32, by decide⟩ false =
      .ok (.Ok ⟨4294967295, by decide⟩) ∧
    -- Non-integer fraction "1.5" rejected
    json.scalar.parse_integer (Str.ofBytes [49, 46, 53]).bytes ⟨32, by decide⟩ false =
      .ok (.Err .Malformed) ∧
    -- Negative value for unsigned "-1" rejected
    json.scalar.parse_integer (Str.ofBytes [45, 49]).bytes ⟨32, by decide⟩ true =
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
    json.scalar.parse_duration (Str.ofBytes [49, 46, 53]).bytes =
      .ok (.Err .Malformed) ∧
    -- "s" -> too short rejected
    json.scalar.parse_duration (Str.ofBytes [115]).bytes =
      .ok (.Err .Malformed) :=
  ⟨rfl, rfl⟩

private def testColumn (number : Std.U32) (name jsonName : Str) : descriptor.schema.Column :=
  ⟨name, jsonName, number, ⟨8, by decide⟩, none, false, some (Str.ofBytes [103]),
    true, false, false, ⟨alloc.vec.Vec.new _⟩⟩

private def firstColumn := testColumn ⟨1, by decide⟩
  (Str.ofBytes [97, 95, 98]) (Str.ofBytes [97, 66])
private def secondColumn := testColumn ⟨2, by decide⟩ (Str.ofBytes [99]) (Str.ofBytes [99])

private def testSchema : descriptor.schema.Schema :=
  ⟨Str.ofBytes [], ⟨⟨0, by decide⟩, ⟨0, by decide⟩, none⟩, false, alloc.vec.Vec.new _,
    ⟨[⟨⟨0, by decide⟩, Str.ofBytes [77], ⟨[firstColumn, secondColumn], by decide⟩,
      false, ⟨alloc.vec.Vec.new _⟩⟩], by decide⟩, alloc.vec.Vec.new _, alloc.vec.Vec.new _,
    alloc.vec.Vec.new _, ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩,
    ⟨⟨[(Str.ofBytes [77]).bytes], by decide⟩, ⟨[.Key ⟨0, by decide⟩], by decide⟩⟩,
    ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩,
    ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _,
      alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩⟩

private def testMethod : descriptor.Method :=
  ⟨Str.ofBytes [109], Str.ofBytes [77], .Requirements, .ReadOnly, alloc.vec.Vec.new _,
    none, none, none, false, none⟩

/-- An ignored null cannot occupy the group. The second arm with explicit
    false presence remains in the decoded row. -/
private theorem null_then_other_arm_reduce :
    request.json.decode testSchema testMethod
      (Str.ofBytes [123, 34, 97, 66, 34, 58, 110, 117, 108, 108, 44, 34, 99, 34, 58, 102, 97, 108, 115, 101, 125]).bytes =
    .ok (.Ok ⟨⟨[⟨⟨[⟨Str.ofBytes [99], ⟨[.Word ⟨0, by decide⟩], by decide⟩, true,
      some (Str.ofBytes [103]), ⟨1, by decide⟩⟩], by decide⟩, false⟩], by decide⟩⟩) := rfl

/-- Both spellings of one protobuf field conflict even if its first use was
    ignored. Two present arms of the same group also conflict. -/
private theorem duplicate_and_conflict_reduce :
    request.json.decode testSchema testMethod
      (Str.ofBytes [123, 34, 97, 66, 34, 58, 110, 117, 108, 108, 44, 34, 97, 95, 98, 34, 58, 116, 114, 117, 101, 125]).bytes =
      .ok (.Err .Malformed) ∧
    request.json.decode testSchema testMethod
      (Str.ofBytes [123, 34, 97, 66, 34, 58, 102, 97, 108, 115, 101, 44, 34, 99, 34, 58, 116, 114, 117, 101, 125]).bytes =
      .ok (.Err .Malformed) :=
  ⟨rfl, rfl⟩

private theorem negative_zero_and_mask_reduce :
    request.json.validate_float (.Number (Str.ofBytes [45, 48, 46, 48]).bytes) =
      .ok (.Ok true) ∧
    request.json.validate_float (.Number (Str.ofBytes [48, 46, 48, 101, 55]).bytes) =
      .ok (.Ok false) ∧
    request.json.parse_field_mask (Str.ofBytes [97, 46, 96, 98, 44, 99, 96, 44, 102, 111, 111, 66, 97, 114]).bytes =
      .ok (.Ok ⟨[(Str.ofBytes [97, 46, 96, 98, 44, 99, 96]).bytes,
        (Str.ofBytes [102, 111, 111, 95, 98, 97, 114]).bytes], by decide⟩) :=
  ⟨rfl, rfl, rfl⟩

/-- An unsigned integer can represent mathematical zero, even with a minus
    sign. The neighboring nonzero fraction is outside the integer domain. -/
private theorem unsigned_zero_boundary_reduce :
    json.scalar.parse_integer (Str.ofBytes [45, 48]).bytes ⟨32, by decide⟩ true =
      .ok (.Ok ⟨0, by decide⟩) ∧
    json.scalar.parse_integer (Str.ofBytes [45, 48, 46, 49]).bytes ⟨32, by decide⟩ true =
      .ok (.Err .Malformed) :=
  ⟨rfl, rfl⟩

#reduce json.scalar.parse_integer (Str.ofBytes [49, 101, 50]).bytes ⟨32, by decide⟩ true
#reduce request.json.decode_base64 (Str.ofBytes [97, 71, 107, 61]).bytes
#reduce json.scalar.parse_timestamp (Str.ofBytes [49, 57, 55, 48, 45, 48, 49, 45, 48, 49, 84, 48, 48, 58, 48, 48, 58, 48, 48, 90]).bytes
#reduce json.scalar.parse_timestamp (Str.ofBytes [49, 57, 55, 48, 45, 48, 49, 45, 48, 49, 84, 48, 49, 58, 48, 48, 58, 48, 48, 46, 53, 90]).bytes
#reduce json.scalar.parse_timestamp (Str.ofBytes [49, 57, 55, 48, 45, 49, 51, 45, 48, 49, 84, 48, 48, 58, 48, 48, 58, 48, 48, 90]).bytes
#reduce json.scalar.parse_duration (Str.ofBytes [49, 46, 53, 115]).bytes

end Closed

#print axioms map_json_error_total
#print axioms map_json_error_iff
#print axioms decode_oversized
#print axioms decode_invalid_utf8
#print axioms decode_header_refusal
#print axioms parse_integer_reduce
#print axioms decode_base64_reduce
#print axioms parse_duration_malformed_reduce
#print axioms null_then_other_arm_reduce
#print axioms duplicate_and_conflict_reduce
#print axioms negative_zero_and_mask_reduce
#print axioms unsigned_zero_boundary_reduce

end AuthzProof.ProtoJson
