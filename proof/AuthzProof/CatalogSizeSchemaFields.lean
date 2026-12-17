module
public import AuthzProof.CatalogSizeSchemaBuild

/-! Reusable declaration/extension/message invariants for the schema field
    pipeline.  The full `Column.read` bound is isolated as the explicit
    predicate `ColumnReadOptionsBound`; the lemmas here keep the parsed
    declaration queue and the partially built schema invariants reusable
    without touching generated definitions. -/

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.CatalogSizeSchemaFields
open AuthzProof
open AuthzProof.CatalogSize
open AuthzProof.CatalogSizePipeline
open AuthzProof.CatalogSizeSchema
open AuthzProof.CatalogSizeSchemaBuild

/-- A decoded declaration has bounded options and a bounded flattened payload. -/
def DeclarationBounded (L : Nat) (declaration : descriptor.schema.fields.Declaration) : Prop :=
  RecordBounded L declaration.record ∧
    AuthzProof.ClientGatewayLaws.RecordMerged.allBytes declaration.record.fields.val ≤ L

/-- Every queued declaration at the current breadth-first level is bounded. -/
def DeclarationsBounded (L : Nat)
    (declarations : alloc.vec.Vec descriptor.schema.fields.Declaration) : Prop :=
  ∀ declaration ∈ declarations.val, DeclarationBounded L declaration

/-- The isolated column-read obligation: every successful `Column.read`
    returns options bounded by the parent record's byte budget. -/
def ColumnReadOptionsBound (L : Nat) : Prop :=
  ∀ {r : descriptor.record.Record}
    {inherited : descriptor.schema.fields.Features}
    {oneofs : Slice name.Text} {proto3 extension : Bool}
    {column : descriptor.schema.Column},
    RecordBounded L r →
    AuthzProof.ClientGatewayLaws.RecordMerged.allBytes r.fields.val ≤ L →
    L < UScalarTy.Usize.size →
    descriptor.schema.fields.Column.read r inherited oneofs proto3 extension =
      .ok (.Ok column) →
    RecordBounded L column.options

/-- The state invariant for the `read_level` loop: the accumulated schema
    still satisfies `SchemaOptionsBounded` and the next-level declarations
    remain bounded. -/
def ReadLevelStateBound (L : Nat) (self : descriptor.schema.Schema)
    (next : alloc.vec.Vec descriptor.schema.fields.Declaration) : Prop :=
  SchemaOptionsBounded L self ∧ DeclarationsBounded L next

theorem vec_push_val {α : Type} {v v' : alloc.vec.Vec α} {x : α}
    (h : alloc.vec.Vec.push v x = .ok v') : v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  split at h
  · cases h
    rfl
  · cases h

theorem recordBounded_and_allBytes_of_parse {L : Nat} {parent : descriptor.record.Record}
    {field : wire.Field} {data : Slice Std.U8} {child : descriptor.record.Record}
    (hb : RecordBounded L parent) (hfield : field ∈ parent.fields.val)
    (hdata : field.value = .Bytes data)
    (hparse : descriptor.record.Record.parse data = .ok (.Ok child)) :
    RecordBounded L child ∧
      AuthzProof.ClientGatewayLaws.RecordMerged.allBytes child.fields.val ≤ L := by
  have hparsed := recordBounded_of_parse_payloads hparse
  have hlen : data.val.length ≤ L := hb.2 field hfield data hdata
  refine ⟨⟨Nat.le_trans hparsed.1.1 hlen, ?_⟩, Nat.le_trans hparsed.2 hlen⟩
  intro f hf bytes hbytes
  exact Nat.le_trans (hparsed.1.2 f hf bytes hbytes) hlen

theorem declarationsBounded_push {L : Nat}
    {declarations declarations' : alloc.vec.Vec descriptor.schema.fields.Declaration}
    {declaration : descriptor.schema.fields.Declaration}
    (hb : DeclarationsBounded L declarations)
    (hd : DeclarationBounded L declaration)
    (hpush : alloc.vec.Vec.push declarations declaration = .ok declarations') :
    DeclarationsBounded L declarations' := by
  intro item hitem
  have hv := vec_push_val hpush
  rw [hv, List.mem_append, List.mem_singleton] at hitem
  cases hitem with
  | inl old => exact hb item old
  | inr same =>
    subst same
    exact hd

theorem schemaOptionsBounded_push_message {L : Nat}
    {schema : descriptor.schema.Schema} {message : descriptor.schema.Message}
    {messages : alloc.vec.Vec descriptor.schema.Message}
    (hb : SchemaOptionsBounded L schema)
    (hoptions : RecordBounded L message.options)
    (hcolumns : ∀ column ∈ message.fields.val, RecordBounded L column.options)
    (hpush : alloc.vec.Vec.push schema.messages message = .ok messages) :
    SchemaOptionsBounded L { schema with messages := messages } := by
  have hv := vec_push_val hpush
  refine ⟨hb.1, ?_, hb.2.2⟩
  intro old hold
  rw [hv, List.mem_append, List.mem_singleton] at hold
  cases hold with
  | inl prior => exact hb.2.1 old prior
  | inr same =>
    subst same
    exact ⟨hoptions, hcolumns⟩

theorem schemaOptionsBounded_push_extension {L : Nat}
    {schema : descriptor.schema.Schema} {extension : descriptor.schema.Extension}
    {extensions : alloc.vec.Vec descriptor.schema.Extension}
    (hb : SchemaOptionsBounded L schema)
    (hfield : RecordBounded L extension.field.options)
    (hpush : alloc.vec.Vec.push schema.extensions extension = .ok extensions) :
    SchemaOptionsBounded L { schema with extensions := extensions } := by
  have hv := vec_push_val hpush
  refine ⟨hb.1, hb.2.1, hb.2.2.1, ?_⟩
  intro old hold
  rw [hv, List.mem_append, List.mem_singleton] at hold
  cases hold with
  | inl prior => exact hb.2.2.2 old prior
  | inr same =>
    subst same
    exact hfield

end AuthzProof.CatalogSizeSchemaFields
