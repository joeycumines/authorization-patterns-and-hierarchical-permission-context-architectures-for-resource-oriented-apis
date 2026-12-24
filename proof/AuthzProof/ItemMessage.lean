module
public import AuthzProof.BatchFields
public import AuthzProof.FieldLookup

/-! The message a batch's items are (register.rs `item_message`): the message of a top-level
repeated field of the request, when that field holds messages and the schema defines its type.

Contract: index.html §4.2 (a batch binds its items to a repeated field of the request). The law
is stated over the field found by `Named` (the first field with that name) and the schema's
first message with the field's type name. -/

@[expose] public section
open Aeneas.Bounded authz
open core.slice.iter
namespace AuthzProof.ItemMessage
open AuthzProof.FieldLookup

/-- The outcome of `item_message` as the rule states it. -/
def Spec (self : descriptor.schema.Schema) (input : descriptor.schema.Message) (items : Str)
    (out : Option descriptor.schema.Message) : Prop :=
  match Named input items.bytes.val with
  | none => out = none
  | some c =>
      if c.kind.val = 11 ∧ c.repeated = true then
        match c.type_name with
        | none => out = none
        | some tn => Scan.Lookup (fun m => m.name = tn) self.messages.val out
      else out = none

/-- Field and schema lookup both choose the first matching declaration,
    including when the named field cannot supply an item message. -/
theorem item_message_iff (self : descriptor.schema.Schema) [NameTables.Indexed self] (input : descriptor.schema.Message)
    (items : Str) (out : Option descriptor.schema.Message) :
    descriptor.register.Schema.item_message self input items = .ok out ↔
      Spec self input items out := by
  obtain ⟨field,run,choice⟩ := SchemaRules.field_choice input items
  rw [named_ok, Result.ok.injEq] at run
  rw [(SchemaRules.item_message_gives self input items).iff, Spec, run]
  simp only [SchemaRules.ItemMessage, choice, exists_eq_left]
  cases field with
  | none => rfl
  | some c =>
    have kind : c.kind = (⟨11,by decide⟩ : Std.U8) ↔ c.kind.val = 11 :=
      ⟨fun h => congrArg UScalar.val h, fun h => UScalar.val_inj h⟩
    cases ty : c.type_name <;> simp [kind, ty]

#print axioms item_message_iff
end AuthzProof.ItemMessage
