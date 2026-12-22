module
public import AuthzProof.RequestTree
public import AuthzProof.ProtoJsonPresence

/-! A JSON scalar never refers to a row. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do

set_option linter.deprecated.syntax false

namespace AuthzProof.RequestJsonValues
open Triple RequestPaths RequestTree

@[local spec] theorem enumeration_any (s n) :
    ⦃⌜True⌝⦄ descriptor.schema.Schema.enumeration s n ⦃⇓? _ => ⌜True⌝⦄ := any _
@[local spec] theorem enum_by_name_any (v n) : ⦃⌜True⌝⦄ request.json.enum_by_name v n ⦃⇓? _ => ⌜True⌝⦄ := any _
@[local spec] theorem enum_has_value_any (v n) : ⦃⌜True⌝⦄ request.json.enum_has_value v n ⦃⇓? _ => ⌜True⌝⦄ := any _
@[local spec] theorem parse_integer_any (b w u) :
    ⦃⌜True⌝⦄ json.scalar.parse_integer b w u ⦃⇓? _ => ⌜True⌝⦄ := any _
@[local spec] theorem validate_float_any (v) : ⦃⌜True⌝⦄ request.json.validate_float v ⦃⇓? _ => ⌜True⌝⦄ := any _
@[local spec] theorem base64_any (b) : ⦃⌜True⌝⦄ request.json.decode_base64 b ⦃⇓? _ => ⌜True⌝⦄ := any _
@[local spec] theorem str_eq_any (t s) : ⦃⌜True⌝⦄ Str.eq t s ⦃⇓? _ => ⌜True⌝⦄ := any _

/-! ## Values -/

/-- A value that refers to no row. -/
def Plain (v : request.Value) : Prop := ∀ x, refers v x = 0

@[grind ←] theorem plain_bytes (b) : Plain (.Bytes b) := fun _ => rfl
@[grind ←] theorem plain_word (w) : Plain (.Word w) := fun _ => rfl

@[local spec] theorem decode_enum_spec (s c v) : ⦃⌜True⌝⦄ request.json.decode_enum s c v
    ⦃⇓? r => ⌜∀ p, r = .Ok p → Plain p.1⌝⦄ := by
  unfold request.json.decode_enum
  returned <;> grind

set_option maxHeartbeats 4000000 in
theorem decode_scalar_spec (s c v) : ⦃⌜True⌝⦄ request.json.decode_scalar s c v
    ⦃⇓? r => ⌜∀ p, r = .Ok p → Plain p.1⌝⦄ := by
  unfold request.json.decode_scalar
  returned <;> grind

end AuthzProof.RequestJsonValues
