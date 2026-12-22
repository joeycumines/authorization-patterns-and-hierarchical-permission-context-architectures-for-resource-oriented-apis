module
public import AuthzProof.ProtoJsonPresence

/-! The primitive representations used by Boolean and string fields. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do

set_option linter.deprecated.syntax false

namespace AuthzProof.ProtoJson
open Triple

abbrev ScalarResult := core.result.Result (request.Value × Bool) wire.DecodeError

def Populated (c : descriptor.schema.Column) (nondefault : Prop) : Prop :=
  c.explicit = true ∨ c.repeated = true ∨ nondefault

inductive BooleanField (c : descriptor.schema.Column) : json.Value → ScalarResult → Prop
  | value {input present : Bool} {word : Std.U64}
      (binary : word.val = input.toNat) (pop : present = true ↔ Populated c (input = true)) :
      BooleanField c (.Bool input) (.Ok (.Word word, present))
  | malformed {input : json.Value} (wrong : ∀ b, input ≠ .Bool b) :
      BooleanField c input (.Err .Malformed)

inductive TextField (c : descriptor.schema.Column) : json.Value → ScalarResult → Prop
  | value {input : Str} {bytes : alloc.vec.Vec Std.U8} {present : Bool}
      (utf8 : bytes.val = input.bytes.val) (pop : present = true ↔ Populated c (input.bytes.val ≠ [])) :
      TextField c (.String input) (.Ok (.Bytes bytes, present))
  | malformed {input : json.Value} (wrong : ∀ t, input ≠ .String t) :
      TextField c input (.Err .Malformed)

private theorem bool_equal {b b' : Bool} (h : b = true ↔ b' = true) : b = b' := by
  cases b <;> cases b' <;> simp_all

theorem BooleanField.unique {c input r r'} (h : BooleanField c input r)
    (h' : BooleanField c input r') : r = r' := by
  cases h with
  | value binary pop =>
    cases h' with
    | value binary' pop' =>
      rw [UScalar.val_inj (binary.trans binary'.symm), bool_equal (pop.trans pop'.symm)]
    | malformed wrong => exact (wrong _ rfl).elim
  | malformed wrong =>
    cases h' with
    | value _ _ => exact (wrong _ rfl).elim
    | malformed _ => rfl

theorem TextField.unique {c input r r'} (h : TextField c input r)
    (h' : TextField c input r') : r = r' := by
  cases h with
  | value utf8 pop =>
    cases h' with
    | value utf8' pop' =>
      rw [Slice.val_inj (utf8.trans utf8'.symm), bool_equal (pop.trans pop'.symm)]
    | malformed wrong => exact (wrong _ rfl).elim
  | malformed wrong =>
    cases h' with
    | value _ _ => exact (wrong _ rfl).elim
    | malformed _ => rfl

theorem boolean_field_spec (schema : descriptor.schema.Schema) (c : descriptor.schema.Column)
    (v : json.Value) (kind : c.kind.val = 8) :
    ⦃⌜True⌝⦄ request.json.decode_scalar schema c v ⦃⇓ r => ⌜BooleanField c v r⌝⦄ := by
  have kindEq : c.kind = ⟨8, by decide⟩ := UScalar.val_inj kind
  cases c with
  | mk name jsonName number k type repeated oneof explicit utf8 delimited options =>
    change k = _ at kindEq
    subst k
    apply total_iff.mpr
    intro _
    cases v with
    | Bool b =>
      cases b <;> cases explicit <;> cases repeated <;>
        exact ⟨_, rfl, .value rfl (by simp [Populated])⟩
    | _ =>
      exact ⟨_, rfl, .malformed (by intro b e; cases e)⟩

theorem text_field_spec (schema : descriptor.schema.Schema) (c : descriptor.schema.Column)
    (v : json.Value) (kind : c.kind.val = 9) :
    ⦃⌜True⌝⦄ request.json.decode_scalar schema c v ⦃⇓ r => ⌜TextField c v r⌝⦄ := by
  have kindEq : c.kind = ⟨9, by decide⟩ := UScalar.val_inj kind
  cases c with
  | mk name jsonName number k type repeated oneof explicit utf8 delimited options =>
    change k = _ at kindEq
    subst k
    cases v with
    | String text =>
      let col : descriptor.schema.Column :=
        ⟨name, jsonName, number, ⟨9, by decide⟩, type, repeated, oneof, explicit, utf8, delimited, options⟩
      change ⦃⌜True⌝⦄ (show Result ScalarResult from do
        let empty ← alloc.string.String.is_empty text
        let s ← alloc.string.String.as_bytes text
        let bytes ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
        if explicit then Result.ok (.Ok (.Bytes bytes, true))
        else if repeated then Result.ok (.Ok (.Bytes bytes, true))
        else Result.ok (.Ok (.Bytes bytes, !empty)))
        ⦃⇓ r => ⌜TextField col (.String text) r⌝⦄
      mvcgen -trivial <;> exact .value rfl (by simp_all [Populated])
    | _ => exact total_iff.mpr fun _ => ⟨_, rfl, .malformed (by intro t e; cases e)⟩

theorem boolean_field_iff (schema : descriptor.schema.Schema) (c : descriptor.schema.Column)
    (v : json.Value) (kind : c.kind.val = 8) (r : ScalarResult) :
    request.json.decode_scalar schema c v = .ok r ↔ BooleanField c v r := by
  obtain ⟨actual, run, spec⟩ := total (boolean_field_spec schema c v kind) trivial
  rw [run, Result.ok.injEq]
  exact ⟨fun same => same ▸ spec, spec.unique⟩

theorem text_field_iff (schema : descriptor.schema.Schema) (c : descriptor.schema.Column)
    (v : json.Value) (kind : c.kind.val = 9) (r : ScalarResult) :
    request.json.decode_scalar schema c v = .ok r ↔ TextField c v r := by
  obtain ⟨actual, run, spec⟩ := total (text_field_spec schema c v kind) trivial
  rw [run, Result.ok.injEq]
  exact ⟨fun same => same ▸ spec, spec.unique⟩

end AuthzProof.ProtoJson
