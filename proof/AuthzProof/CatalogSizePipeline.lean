module
public import AuthzProof.CatalogSize

/-! Pipeline invariant definitions towards `Catalog.interpret`.

    `SchemaOptionsBounded` records the only schema fact needed for the
    byte-length half of `StructuralCatalogBound`: every stored options record
    is `RecordBounded`.  The remaining schema/registration transition proofs
    are still open; this module compiles the invariant and its projections so
    the next proof layer can be added without restating definitions. -/

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.CatalogSizePipeline
open AuthzProof
open AuthzProof.CatalogSize

/-- Every stored options record of a decoded schema is bounded by `L`. -/
def SchemaOptionsBounded (L : Nat) (schema : descriptor.schema.Schema) : Prop :=
  (∀ file ∈ schema.files.val, RecordBounded L file.options) ∧
  (∀ message ∈ schema.messages.val,
    RecordBounded L message.options ∧
      ∀ column ∈ message.fields.val, RecordBounded L column.options) ∧
  (∀ service ∈ schema.services.val,
    RecordBounded L service.options ∧
      ∀ rpc ∈ service.methods.val, RecordBounded L rpc.options) ∧
  (∀ extension ∈ schema.extensions.val, RecordBounded L extension.field.options)

theorem schemaOptionsBounded_files {L : Nat} {schema : descriptor.schema.Schema}
    (h : SchemaOptionsBounded L schema) {file : descriptor.schema.File}
    (hm : file ∈ schema.files.val) : RecordBounded L file.options := h.1 file hm

theorem schemaOptionsBounded_messages {L : Nat} {schema : descriptor.schema.Schema}
    (h : SchemaOptionsBounded L schema) {message : descriptor.schema.Message}
    (hm : message ∈ schema.messages.val) : RecordBounded L message.options :=
  (h.2.1 message hm).1

theorem schemaOptionsBounded_columns {L : Nat} {schema : descriptor.schema.Schema}
    (h : SchemaOptionsBounded L schema) {message : descriptor.schema.Message}
    (hm : message ∈ schema.messages.val) {column : descriptor.schema.Column}
    (hc : column ∈ message.fields.val) : RecordBounded L column.options :=
  (h.2.1 message hm).2 column hc

theorem schemaOptionsBounded_services {L : Nat} {schema : descriptor.schema.Schema}
    (h : SchemaOptionsBounded L schema) {service : descriptor.schema.Service}
    (hm : service ∈ schema.services.val) : RecordBounded L service.options :=
  (h.2.2.1 service hm).1

theorem schemaOptionsBounded_rpcs {L : Nat} {schema : descriptor.schema.Schema}
    (h : SchemaOptionsBounded L schema) {service : descriptor.schema.Service}
    (hm : service ∈ schema.services.val) {rpc : descriptor.schema.Rpc}
    (hr : rpc ∈ service.methods.val) : RecordBounded L rpc.options :=
  (h.2.2.1 service hm).2 rpc hr

theorem schemaOptionsBounded_extensions {L : Nat} {schema : descriptor.schema.Schema}
    (h : SchemaOptionsBounded L schema) {extension : descriptor.schema.Extension}
    (hm : extension ∈ schema.extensions.val) :
    RecordBounded L extension.field.options := h.2.2.2 extension hm

end AuthzProof.CatalogSizePipeline
