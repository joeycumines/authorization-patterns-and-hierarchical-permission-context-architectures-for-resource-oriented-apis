module
public import AuthzProof.GuardsTotal
public import AuthzProof.ShapeEdges
public import AuthzProof.SchemaExtent

/-! The catalog facts needed to select fields, and closed checks of guard
    metadata extraction (§4.5). -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.FieldGuards

theorem grounded_shape_of_decode {bytes tags schema resource shape}
    (decoded : descriptor.schema.Schema.decode bytes tags = .ok (.Ok schema))
    (input : SchemaRules.ShapeInput schema resource)
    (built : SchemaRules.WriterShape schema resource (.Ok shape)) :
    GuardsTotal.Grounded shape.messages.val := by
  have run := ((SchemaRules.shape_gives input).iff _).mpr built
  obtain ⟨cap, rows, members⟩ := SchemaTotalBound.shape_bounds_of_decode decoded run
  have room : (16777216 : Nat) + 1 < UScalarTy.Usize.size := by decide
  have small : GuardsTotal.size shape.messages.val ≤ bytes.val.length := members
  exact ⟨SchemaRules.closed_shape built, by omega, by omega⟩

#print axioms grounded_shape_of_decode

section Closed

private def txt (bytes : List Nat) (fits : bytes.length < UScalarTy.Usize.size := by decide)
    (byteRange : ∀ x ∈ bytes, x < 256 := by decide) : Str :=
  Str.ofBytes bytes fits byteRange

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
