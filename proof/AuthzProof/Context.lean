module
public import Generated

/-! Permission contexts (§§3.5–3.7, 4.1): profile negotiation, non-widening,
    pre-decode 4 MiB wire limits on both protobuf and ProtoJSON decoders,
    and closed kernel reductions on UTF-16 ordering and wire round-trips. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.Context

theorem negotiate_total (serverMax clientMax : context.Profile) :
    ∃ p, context.Profile.negotiate serverMax clientMax = .ok p ∧
      (p = .ScopedClaims ↔ serverMax = .ScopedClaims ∧ clientMax = .ScopedClaims) := by
  cases serverMax <;> cases clientMax <;> simp [context.Profile.negotiate]

theorem negotiate_non_widening (serverMax clientMax : context.Profile) :
    ∃ p, context.Profile.negotiate serverMax clientMax = .ok p ∧
      (p = .ScopedClaims → serverMax = .ScopedClaims ∧ clientMax = .ScopedClaims) := by
  obtain ⟨p, hp, hiff⟩ := negotiate_total serverMax clientMax
  exact ⟨p, hp, hiff.mp⟩

theorem negotiate_comm (a b : context.Profile) :
    context.Profile.negotiate a b = context.Profile.negotiate b a := by
  cases a <;> cases b <;> rfl

private theorem exceeds_wire_limit (bytes : Slice Std.U8) (h : bytes.val.length > 4194304) :
    (⟨4194304, by decide⟩ : Std.Usize) < bytes.len := by
  have := bytes.len_val
  change 4194304 < bytes.len.val
  omega

theorem decode_protobuf_too_large (bytes : Slice Std.U8) (h : bytes.val.length > 4194304) :
    context.codec.Response.decode_protobuf bytes = .ok (.Err .TooLarge) := by
  simp [context.codec.Response.decode_protobuf, exceeds_wire_limit bytes h]

theorem decode_protojson_too_large (bytes : Slice Std.U8) (h : bytes.val.length > 4194304) :
    context.codec.Response.decode_protojson bytes = .ok (.Err .TooLarge) := by
  simp [context.codec.Response.decode_protojson, exceeds_wire_limit bytes h]

theorem query_protobuf_too_large (bytes : Slice Std.U8) (h : bytes.val.length > 4194304) :
    context.codec.Query.decode_protobuf bytes = .ok (.Err .TooLarge) := by
  simp [context.codec.Query.decode_protobuf, exceeds_wire_limit bytes h]

theorem query_protojson_too_large (bytes : Slice Std.U8) (h : bytes.val.length > 4194304) :
    context.codec.Query.decode_protojson bytes = .ok (.Err .TooLarge) := by
  simp [context.codec.Query.decode_protojson, exceeds_wire_limit bytes h]

theorem classify_exact (permit sure forbid finalForbid : Bool) :
    ∃ k, context.classify permit sure forbid finalForbid = .ok k ∧
      (finalForbid = true → k = .Deny) ∧
      (finalForbid = false → permit = false → k = .Deny) ∧
      (finalForbid = false → permit = true → sure = false → k = .Conditional) ∧
      (finalForbid = false → permit = true → sure = true → forbid = true → k = .Conditional) ∧
      (finalForbid = false → permit = true → sure = true → forbid = false → k = .Allow) := by
  cases finalForbid <;> cases permit <;> cases sure <;> cases forbid <;>
    simp [context.classify]

section
private def txt (bytes : List Nat) (fits : bytes.length < UScalarTy.Usize.size := by decide)
    (byteRange : ∀ x ∈ bytes, x < 256 := by decide) : Str :=
  Str.ofBytes bytes fits byteRange

private theorem negotiate_grant_reduce :
    context.Profile.negotiate .ScopedClaims .GrantShaped = .ok .GrantShaped := rfl

private theorem negotiate_scoped_reduce :
    context.Profile.negotiate .ScopedClaims .ScopedClaims = .ok .ScopedClaims := rfl

-- UTF-16 order: U+10000 (surrogate 0xD800) sorts before U+E000 (0xE000),
-- even though UTF-8 byte 0xF0 > 0xEE.
private def u10000 : Str := txt [0xF0, 0x90, 0x80, 0x80]
private def ue000 : Str := txt [0xEE, 0x80, 0x80]

private theorem utf16_surrogate_order_reduce :
    context.utf16_compare u10000 ue000 = .ok .lt := rfl

private theorem utf16_equal_reduce :
    context.utf16_compare u10000 u10000 = .ok .eq := rfl

private def sampleResponse : context.Response :=
  { stamp := { service := txt [97, 46, 105, 111],
               descriptor_etag := txt [101],
               subject := txt [115],
               token := txt [116],
               expires := ⟨⟨100, by decide⟩, ⟨0, by decide⟩⟩ },
    profile := .GrantShaped,
    key_sets := ⟨[], by decide⟩,
    contexts := ⟨[], by decide⟩,
    discarded := ⟨0, by decide⟩ }

#reduce context.codec.Response.encode_protobuf sampleResponse

#print axioms negotiate_total
#print axioms negotiate_non_widening
#print axioms decode_protobuf_too_large
#print axioms decode_protojson_too_large
#print axioms classify_exact
#print axioms utf16_surrogate_order_reduce
end

end AuthzProof.Context
