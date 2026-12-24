module
public import AuthzProof.BindingReads
public import AuthzProof.JsonDecode
public import AuthzProof.RequestBinaryTree
public import AuthzProof.RequestJsonTree

/-! Both decoders return on every byte string, and every message they accept is
    one that binding can read. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
set_option linter.deprecated.syntax false

namespace AuthzProof.DecodedSound
open Triple RequestPaths BindingReads RequestBinaryBound

/-- The binary decoder refuses a longer message. -/
theorem binary_short {schema : descriptor.schema.Schema} {method : descriptor.Method} {bytes : Slice Std.U8}
    {m : request.Message} (accepted : request.binary.decode schema method bytes = .ok (.Ok m)) :
    bytes.val.length ≤ 4194304 := by
  apply Nat.le_of_not_gt
  intro big
  unfold request.binary.decode at accepted
  have over : (⟨4194304, by decide⟩ : Std.Usize) < bytes.len := by
    change 4194304 < bytes.len.val
    simpa using big
  simp [over] at accepted

/-- **Termination and invariant**, for the binary format. -/
@[spec] theorem binary_spec (schema : descriptor.schema.Schema) [NameTables.Indexed schema] (method : descriptor.Method) (bytes : Slice Std.U8) :
    ⦃⌜True⌝⦄ request.binary.decode schema method bytes ⦃⇓ r => ⌜∀ m, r = .Ok m → Sound m⌝⦄ := by
  refine total_iff.mpr fun _ => ?_
  obtain ⟨r, eq, post⟩ := RequestBinaryBound.decode_spec schema method bytes
  refine ⟨r, eq, fun m ok => ?_⟩
  subst ok
  have tree := RequestBinaryTree.decode_tree eq
  obtain ⟨_, weight, values⟩ := post m rfl
  have short := binary_short eq
  refine ⟨tree, ?_, fun r hr f hf b hb => ?_⟩
  · have : rowsWeight m.rows = (m.rows.val.map rowWeight).sum := rfl
    omega
  · have := ((values r hr f hf _ hb).2 b rfl).2; omega

/-- **Termination and invariant**, for the JSON format. -/
@[spec] theorem json_spec (schema : descriptor.schema.Schema) [NameTables.Indexed schema] (method : descriptor.Method) (bytes : Slice Std.U8) :
    ⦃⌜True⌝⦄ request.json.decode schema method bytes ⦃⇓ r => ⌜∀ m, r = .Ok m → Sound m⌝⦄ := by
  refine total_iff.mpr fun _ => ?_
  obtain ⟨r, eq, post⟩ := total_iff.mp (JsonDecode.decode_spec schema method bytes) trivial
  refine ⟨r, eq, fun m ok => ?_⟩
  subst ok
  have tree := RequestJsonTree.decode_tree eq
  have light := post m rfl
  have weight := light.weight
  have short := light.short
  refine ⟨tree, ?_, fun r hr f hf b hb => ?_⟩
  · have : rowsWeight m.rows = (m.rows.val.map rowWeight).sum := rfl
    omega
  · have := light.slim r hr f hf _ hb b rfl; omega

end AuthzProof.DecodedSound
