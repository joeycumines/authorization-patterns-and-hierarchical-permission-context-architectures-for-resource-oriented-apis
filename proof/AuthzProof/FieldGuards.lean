module
public import AuthzProof.Selectors
public import AuthzProof.Prefix

/-! Field Guard metadata extraction and validation (§4.5). The universal law
    relates permission identity as stored in writer metadata; closed kernel
    reductions exercise behavior extraction and guard-mask selection on the
    generated definitions. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.FieldGuards
open AuthzProof.Selectors

section Closed

private def txt (bytes : List Nat) (fits : bytes.length < UScalarTy.Usize.size := by decide)
    (byteRange : ∀ x ∈ bytes, x < 256 := by decide) : name.Text :=
  (Str.ofBytes bytes fits byteRange).bytes

private def behaviorField (number : Std.U32) (value : wire.Value) : wire.Field :=
  ⟨number, value⟩

private def makeColumn (options : descriptor.record.Record) : descriptor.schema.Column :=
  { name := txt [], json_name := txt [], number := ⟨1, by decide⟩,
    kind := ⟨9, by decide⟩, type_name := none, repeated := false, real_oneof := none,
    explicit := false, verify_utf8 := false, delimited := false, options }

private def outputOnlyColumn : descriptor.schema.Column :=
  makeColumn ⟨⟨[behaviorField ⟨1052, by decide⟩ (.Varint ⟨3, by decide⟩)], by decide⟩⟩

private def identifierColumn : descriptor.schema.Column :=
  makeColumn ⟨⟨[behaviorField ⟨1052, by decide⟩ (.Bytes ⟨[⟨8, by decide⟩], by decide⟩)], by decide⟩⟩

private def packedColumn : descriptor.schema.Column :=
  makeColumn ⟨⟨[behaviorField ⟨1052, by decide⟩ (.Bytes ⟨[⟨3, by decide⟩, ⟨8, by decide⟩], by decide⟩)], by decide⟩⟩

private def emptyColumn : descriptor.schema.Column :=
  makeColumn ⟨⟨[], by decide⟩⟩

private theorem output_only_reduce :
    descriptor.field_guards.output_only outputOnlyColumn = .ok (.Ok true) := rfl

private theorem identifier_reduce :
    descriptor.field_guards.identifier identifierColumn = .ok (.Ok true) := rfl

private theorem packed_output_only_reduce :
    descriptor.field_guards.output_only packedColumn = .ok (.Ok true) := rfl

private theorem absent_behaviors_reduce :
    descriptor.field_guards.output_only emptyColumn = .ok (.Ok false) := rfl

private theorem malformed_behaviors_reduce :
    descriptor.field_guards.unpack_behaviors
      ⟨[⟨128, by decide⟩], by decide⟩ =
      .ok (.Err descriptor.RegistrationError.MalformedDescriptor) := rfl

#reduce descriptor.field_guards.output_only outputOnlyColumn
#reduce descriptor.field_guards.identifier identifierColumn
#reduce descriptor.field_guards.unpack_behaviors ⟨[⟨128, by decide⟩], by decide⟩

#print axioms output_only_reduce
#print axioms identifier_reduce
#print axioms packed_output_only_reduce
#print axioms absent_behaviors_reduce
#print axioms malformed_behaviors_reduce
end Closed

end AuthzProof.FieldGuards
