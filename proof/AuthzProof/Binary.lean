module
public import AuthzProof.Field

/-! Binary application request decoder laws (§§4.1, 4.4). Proves exact
    protobuf type-to-wire-encoding mapping, pre-framing byte-limit refusal,
    and exercises direct kernel reductions (`rfl`) on scalar normalization,
    word decoding and occurrence framing. -/

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.Binary

inductive WireEncoding : Nat → core.result.Result Std.U8 wire.DecodeError → Prop
  | varint {k : Nat} (h : (3 ≤ k ∧ k ≤ 5) ∨ k = 8 ∨ k = 13 ∨ k = 14 ∨ k = 17 ∨ k = 18) :
      WireEncoding k (.Ok ⟨0, by decide⟩)
  | fixed64 {k : Nat} (h : k = 1 ∨ k = 6 ∨ k = 16) :
      WireEncoding k (.Ok ⟨1, by decide⟩)
  | bytes {k : Nat} (h : k = 9 ∨ k = 12) :
      WireEncoding k (.Ok ⟨2, by decide⟩)
  | fixed32 {k : Nat} (h : k = 2 ∨ k = 7 ∨ k = 15) :
      WireEncoding k (.Ok ⟨5, by decide⟩)
  | unknown {k : Nat}
      (h : k = 0 ∨ k = 10 ∨ k = 11 ∨ 19 ≤ k) :
      WireEncoding k (.Err .UnknownType)

theorem WireEncoding.unique {k a b} (ha : WireEncoding k a) (hb : WireEncoding k b) : a = b := by
  cases ha <;> cases hb <;> first | rfl | omega

theorem encoding_total (kind : Std.U8) :
    ∃ r, request.binary.encoding kind = .ok r ∧ WireEncoding kind.val r := by
  have hk : kind.val < 256 := kind.bound
  unfold request.binary.encoding
  have hcases : kind.val = 1 ∨ kind.val = 2 ∨ kind.val = 3 ∨ kind.val = 4 ∨ kind.val = 5 ∨
      kind.val = 6 ∨ kind.val = 7 ∨ kind.val = 8 ∨ kind.val = 9 ∨ kind.val = 12 ∨
      kind.val = 13 ∨ kind.val = 14 ∨ kind.val = 15 ∨ kind.val = 16 ∨ kind.val = 17 ∨
      kind.val = 18 ∨ (kind.val = 0 ∨ kind.val = 10 ∨ kind.val = 11 ∨ 19 ≤ kind.val) := by omega
  rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have : kind = ⟨1, by decide⟩ := UScalar.val_inj h; subst this
    exact ⟨_, rfl, .fixed64 (.inl rfl)⟩
  · have : kind = ⟨2, by decide⟩ := UScalar.val_inj h; subst this
    exact ⟨_, rfl, .fixed32 (.inl rfl)⟩
  · have : kind = ⟨3, by decide⟩ := UScalar.val_inj h; subst this
    exact ⟨_, rfl, .varint (.inl (by omega))⟩
  · have : kind = ⟨4, by decide⟩ := UScalar.val_inj h; subst this
    exact ⟨_, rfl, .varint (.inl (by omega))⟩
  · have : kind = ⟨5, by decide⟩ := UScalar.val_inj h; subst this
    exact ⟨_, rfl, .varint (.inl (by omega))⟩
  · have : kind = ⟨6, by decide⟩ := UScalar.val_inj h; subst this
    exact ⟨_, rfl, .fixed64 (.inr (.inl rfl))⟩
  · have : kind = ⟨7, by decide⟩ := UScalar.val_inj h; subst this
    exact ⟨_, rfl, .fixed32 (.inr (.inl rfl))⟩
  · have : kind = ⟨8, by decide⟩ := UScalar.val_inj h; subst this
    exact ⟨_, rfl, .varint (.inr (.inl rfl))⟩
  · have : kind = ⟨9, by decide⟩ := UScalar.val_inj h; subst this
    exact ⟨_, rfl, .bytes (.inl rfl)⟩
  · have : kind = ⟨12, by decide⟩ := UScalar.val_inj h; subst this
    exact ⟨_, rfl, .bytes (.inr rfl)⟩
  · have : kind = ⟨13, by decide⟩ := UScalar.val_inj h; subst this
    exact ⟨_, rfl, .varint (.inr (.inr (.inl rfl)))⟩
  · have : kind = ⟨14, by decide⟩ := UScalar.val_inj h; subst this
    exact ⟨_, rfl, .varint (.inr (.inr (.inr (.inl rfl))))⟩
  · have : kind = ⟨15, by decide⟩ := UScalar.val_inj h; subst this
    exact ⟨_, rfl, .fixed32 (.inr (.inr rfl))⟩
  · have : kind = ⟨16, by decide⟩ := UScalar.val_inj h; subst this
    exact ⟨_, rfl, .fixed64 (.inr (.inr rfl))⟩
  · have : kind = ⟨17, by decide⟩ := UScalar.val_inj h; subst this
    exact ⟨_, rfl, .varint (.inr (.inr (.inr (.inr (.inl rfl)))))⟩
  · have : kind = ⟨18, by decide⟩ := UScalar.val_inj h; subst this
    exact ⟨_, rfl, .varint (.inr (.inr (.inr (.inr (.inr rfl)))))⟩
  · refine ⟨.Err .UnknownType, ?_, .unknown h⟩
    rcases h with h0 | h10 | h11 | h19
    · have : kind = ⟨0, by decide⟩ := UScalar.val_inj h0; subst this; rfl
    · have : kind = ⟨10, by decide⟩ := UScalar.val_inj h10; subst this; rfl
    · have : kind = ⟨11, by decide⟩ := UScalar.val_inj h11; subst this; rfl
    · rcases kind with ⟨v, hv⟩
      dsimp at h19
      have h3 : (⟨3, by decide⟩ : Std.U8) ≤ ⟨v, hv⟩ := show 3 ≤ v by omega
      have h5 : ¬((⟨v, hv⟩ : Std.U8) ≤ ⟨5, by decide⟩) := show ¬(v ≤ 5) by omega
      rw [ite_eq_left h3, ite_eq_right h5]
      split <;> first | rfl | (exfalso; rename_i heq; cases heq; omega)

theorem encoding_iff (kind : Std.U8) (r : core.result.Result Std.U8 wire.DecodeError) :
    request.binary.encoding kind = .ok r ↔ WireEncoding kind.val r := by
  obtain ⟨actual, eq, spec⟩ := encoding_total kind
  rw [eq, Result.ok.injEq]
  exact ⟨fun same => same ▸ spec, spec.unique⟩

theorem decode_oversized (schema : descriptor.schema.Schema) (method : descriptor.Method)
    (bytes : Slice Std.U8) (big : 4194304 < bytes.val.length) :
    request.binary.decode schema method bytes = .ok (.Err .TooLarge) := by
  unfold request.binary.decode
  have hgt : bytes.len > (⟨4194304, by decide⟩ : Std.Usize) := by
    change 4194304 < bytes.len.val
    simpa using big
  rw [ite_eq_left hgt]

section Closed

private theorem normalized_reduce :
    -- bool: nonzero -> 1, zero -> 0
    request.binary.normalized ⟨8, by decide⟩ ⟨42, by decide⟩ = .ok ⟨1, by decide⟩ ∧
    request.binary.normalized ⟨8, by decide⟩ ⟨0, by decide⟩ = .ok ⟨0, by decide⟩ ∧
    -- sint32 zigzag: 0 -> 0, 1 -> -1 (2^32 - 1), 2 -> 1, 3 -> -2 (2^32 - 2)
    request.binary.normalized ⟨17, by decide⟩ ⟨0, by decide⟩ = .ok ⟨0, by decide⟩ ∧
    request.binary.normalized ⟨17, by decide⟩ ⟨1, by decide⟩ = .ok ⟨4294967295, by decide⟩ ∧
    request.binary.normalized ⟨17, by decide⟩ ⟨2, by decide⟩ = .ok ⟨1, by decide⟩ ∧
    request.binary.normalized ⟨17, by decide⟩ ⟨3, by decide⟩ = .ok ⟨4294967294, by decide⟩ ∧
    -- sint64 zigzag: 1 -> u64::MAX
    request.binary.normalized ⟨18, by decide⟩ ⟨1, by decide⟩ = .ok ⟨18446744073709551615, by decide⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem occurrence_reduce :
    -- Field 1 varint 150 ([8, 150, 1])
    request.binary.occurrence (Str.ofBytes [8, 150, 1]).bytes ⟨0, by decide⟩ ⟨3, by decide⟩ =
      .ok (.Ok ⟨⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨150, by decide⟩⟩) ∧
    -- Field 3 start-group ([27])
    request.binary.occurrence (Str.ofBytes [27]).bytes ⟨0, by decide⟩ ⟨1, by decide⟩ =
      .ok (.Ok ⟨⟨3, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩⟩) ∧
    -- Invalid tag 0 ([0])
    request.binary.occurrence (Str.ofBytes [0]).bytes ⟨0, by decide⟩ ⟨1, by decide⟩ =
      .ok (.Err .Malformed) :=
  ⟨rfl, rfl, rfl⟩

#reduce request.binary.normalized ⟨17, by decide⟩ ⟨3, by decide⟩
#reduce request.binary.occurrence (Str.ofBytes [8, 150, 1]).bytes ⟨0, by decide⟩ ⟨3, by decide⟩

end Closed

#print axioms encoding_total
#print axioms encoding_iff
#print axioms decode_oversized
#print axioms normalized_reduce
#print axioms occurrence_reduce

end AuthzProof.Binary
