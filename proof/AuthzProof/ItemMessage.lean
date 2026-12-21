module
public import AuthzProof.CatalogInterpret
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
open AuthzProof.CatalogInterpret AuthzProof.FieldLookup

/-- The outcome of `item_message` as the rule states it. -/
def Spec (self : descriptor.schema.Schema) (input : descriptor.schema.Message) (items : name.Text)
    (out : Option descriptor.schema.Message) : Prop :=
  match Named input items.val with
  | none => out = none
  | some c =>
      if c.kind.val = 11 ∧ c.repeated = true then
        match c.type_name with
        | none => out = none
        | some tn => FirstMatch (fun m => m.name = tn) self.messages.val out
      else out = none

/-- A first match that is absent rules out a present one. -/
private theorem no_some_of_none {α : Type} {p : α → Prop} {y : α} :
    ∀ {xs : List α}, FirstMatch p xs none → FirstMatch p xs (some y) → False := by
  intro xs
  induction xs with
  | nil => intro _ h'; exact (show False from h').elim
  | cons x xs ih =>
      intro h h'
      obtain ⟨hn, h⟩ := h
      rcases h' with ⟨hp, _⟩ | ⟨_, h'⟩
      · exact hn hp
      · exact ih h h'

/-- A `FirstMatch` outcome is determined by the list. -/
theorem first_match_unique {α : Type} {p : α → Prop} {xs : List α} :
    ∀ {o o' : Option α}, FirstMatch p xs o → FirstMatch p xs o' → o = o' := by
  induction xs with
  | nil =>
      intro o o' h h'
      cases o <;> cases o' <;> first | rfl | exact (show False from h).elim | exact (show False from h').elim
  | cons x xs ih =>
      intro o o' h h'
      cases o with
      | none =>
          cases o' with
          | none => rfl
          | some y => exact (no_some_of_none h h').elim
      | some y =>
          cases o' with
          | none => exact (no_some_of_none h' h).elim
          | some z =>
              rcases h with ⟨hp, hy⟩ | ⟨hnp, h⟩ <;> rcases h' with ⟨hp', hz⟩ | ⟨hnp', h'⟩
              · rw [hy, hz]
              · exact absurd hp hnp'
              · exact absurd hp' hnp
              · exact ih h h'

/-- `item_message` returns exactly what `Spec` states. -/
theorem item_message_iff (self : descriptor.schema.Schema) (input : descriptor.schema.Message)
    (items : name.Text) (out : Option descriptor.schema.Message) :
    descriptor.register.Schema.item_message self input items = .ok out ↔
      Spec self input items out := by
  have hs : name.Text.as_bytes items = .ok items := rfl
  have key : ∀ k : Std.U8, (k != (⟨11, by decide⟩ : Std.U8)) = true ↔ ¬ k.val = 11 := by
    intro k
    rw [bne_iff_ne]
    exact ⟨fun h e => h (UScalar.val_inj e), fun h e => h (congrArg UScalar.val e)⟩
  unfold descriptor.register.Schema.item_message
  rw [hs, bind_ok, named_ok, bind_ok]
  unfold Spec
  cases hN : Named input items.val with
  | none =>
      dsimp only
      exact ⟨fun h => (Result.ok.inj h).symm, fun h => by rw [h]⟩
  | some c =>
      dsimp only
      by_cases hk : c.kind.val = 11
      · have hn : ¬ (c.kind != (⟨11, by decide⟩ : Std.U8)) = true := fun h => (key c.kind).mp h hk
        by_cases hr : c.repeated = true
        · simp only [hn, hk, hr, true_and, ↓reduceIte]
          cases ht : c.type_name with
          | none =>
              simp only [ite_self]
              exact ⟨fun h => (Result.ok.inj h).symm, fun h => by rw [h]⟩
          | some tn =>
              dsimp only
              obtain ⟨o', hm, fm⟩ := schema_message_exact self tn
              rw [hm]
              constructor
              · intro h
                rw [← Result.ok.inj h]
                exact fm
              · intro h
                exact congrArg Result.ok (first_match_unique fm h)
        · simp only [hn, hr, Bool.false_eq_true, and_false, ↓reduceIte]
          exact ⟨fun h => (Result.ok.inj h).symm, fun h => by rw [h]⟩
      · have hy : (c.kind != (⟨11, by decide⟩ : Std.U8)) = true := (key c.kind).mpr hk
        simp only [hy, hk, false_and, ↓reduceIte]
        exact ⟨fun h => (Result.ok.inj h).symm, fun h => by rw [h]⟩

#print axioms item_message_iff

end AuthzProof.ItemMessage
