module
public import AuthzProof.ProtoJsonPresence

/-! Lookup of descriptor declarations is by the first matching declaration.
    Closed enums additionally test membership in their numeric roster. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
open core.slice.iter

set_option linter.deprecated.syntax false

namespace AuthzProof.ProtoJson
open Triple

private def firstMatch {α β : Type} (test : α → Bool) (found : α → β) (absent : β) (xs : List α) : β :=
  (xs.find? test).elim absent found

private theorem first_match_spec {α β : Type} (test : α → Bool) (found : α → β) (absent : β)
    (body : Iter α → Result (ControlFlow (Iter α) β))
    (step : ∀ it, ⦃⌜True⌝⦄ body it ⦃⇓ flow => ⌜match flow with
      | .cont rest =>
        firstMatch test found absent rest.remaining = firstMatch test found absent it.remaining ∧
          rest.remaining.length < it.remaining.length
      | .done result => result = firstMatch test found absent it.remaining⌝⦄)
    (it : Iter α) :
    ⦃⌜True⌝⦄ loop body it ⦃⇓ result => ⌜result = firstMatch test found absent it.remaining⌝⦄ := by
  refine loop_total (fun t => firstMatch test found absent t.remaining = firstMatch test found absent it.remaining)
    (fun t => t.remaining.length) (fun r => r = firstMatch test found absent it.remaining) ?_ it rfl (Nat.lt_succ_self _)
  intro t prior
  refine total_iff.mpr fun _ => ?_
  obtain ⟨flow, run, exact⟩ := total (step t) trivial
  refine ⟨flow, run, ?_⟩
  cases flow with
  | cont next => exact ⟨exact.1.trans prior, exact.2⟩
  | done r => exact exact.trans prior

macro "first_match_step" : tactic => `(tactic| (
  rintro ⟨_ | ⟨head, rest⟩⟩
  · simp only [IteratorSliceIter.next_nil, bind_ok]
    exact total_iff.mpr fun _ => ⟨_, rfl, rfl⟩
  · simp only [IteratorSliceIter.next_cons, bind_ok]
    mvcgen <;> simp_all [firstMatch]))

private theorem firstMatch_id {α : Type} (test : α → Bool) (items : List α) :
    firstMatch test some none items = items.find? test := by
  unfold firstMatch
  cases items.find? test <;> rfl

def FieldNumber (msg : descriptor.schema.Message) (number : Std.U32) : Option descriptor.schema.Column :=
  msg.fields.val.find? fun c => decide (c.number = number)

theorem field_number_spec (msg : descriptor.schema.Message) (number : Std.U32) :
    ⦃⌜True⌝⦄ descriptor.schema.Message.field msg number ⦃⇓ r => ⌜r = FieldNumber msg number⌝⦄ := by
  have walk (it : Iter descriptor.schema.Column) :
      ⦃⌜True⌝⦄ descriptor.schema.Message.field_loop it number
      ⦃⇓ r => ⌜r = it.remaining.find? (fun c => decide (c.number = number))⌝⦄ := by
    unfold descriptor.schema.Message.field_loop
    simpa only [firstMatch_id] using
      first_match_spec (fun (c : descriptor.schema.Column) => decide (c.number = number)) some none
        (descriptor.schema.Message.field_loop.body number)
        (by unfold descriptor.schema.Message.field_loop.body; first_match_step) it
  unfold descriptor.schema.Message.field
  mvcgen [walk] <;> simp_all [FieldNumber]

def EnumType (schema : descriptor.schema.Schema) (name : Str) : Option descriptor.schema.Enum :=
  schema.enums.val.find? fun e => decide (e.name = name)

theorem enum_type_spec (schema : descriptor.schema.Schema) (name : Str) :
    ⦃⌜True⌝⦄ descriptor.schema.Schema.enumeration schema name ⦃⇓ r => ⌜r = EnumType schema name⌝⦄ := by
  have walk (it : Iter descriptor.schema.Enum) :
      ⦃⌜True⌝⦄ descriptor.schema.Schema.enumeration_loop it name
      ⦃⇓ r => ⌜r = it.remaining.find? (fun e => decide (e.name = name))⌝⦄ := by
    unfold descriptor.schema.Schema.enumeration_loop
    simpa only [firstMatch_id] using
      first_match_spec (fun (e : descriptor.schema.Enum) => decide (e.name = name)) some none
        (descriptor.schema.Schema.enumeration_loop.body name)
        (by unfold descriptor.schema.Schema.enumeration_loop.body; first_match_step) it
  unfold descriptor.schema.Schema.enumeration
  mvcgen [walk] <;> simp_all [EnumType]

def EnumName (values : List (Str × Std.I32)) (name : Str) : Option Std.I32 :=
  (values.find? fun e => decide (e.1 = name)).map (·.2)

theorem enum_name_spec (values : Slice (Str × Std.I32)) (name : Str) :
    ⦃⌜True⌝⦄ request.json.enum_by_name values name ⦃⇓ r => ⌜r = EnumName values.val name⌝⦄ := by
  have walk (it : Iter (Str × Std.I32)) :
      ⦃⌜True⌝⦄ request.json.enum_by_name_loop it name
      ⦃⇓ r => ⌜r = EnumName it.remaining name⌝⦄ := by
    unfold request.json.enum_by_name_loop
    have shape (items : List (Str × Std.I32)) :
        firstMatch (fun e => decide (e.1 = name)) (fun e => some e.2) none items =
          EnumName items name := by
      unfold firstMatch EnumName
      cases items.find? (fun e => decide (e.1 = name)) <;> rfl
    simpa only [shape] using
      first_match_spec (fun e => decide (e.1 = name)) (fun e => some e.2) none
        (request.json.enum_by_name_loop.body name)
        (by unfold request.json.enum_by_name_loop.body; first_match_step) it
  unfold request.json.enum_by_name
  mvcgen [walk] <;> simp_all

def EnumNumber (values : List (Str × Std.I32)) (n : Std.I32) : Prop :=
  ∃ e ∈ values, e.2 = n

theorem enum_number_spec (values : Slice (Str × Std.I32)) (n : Std.I32) :
    ⦃⌜True⌝⦄ request.json.enum_has_value values n
    ⦃⇓ r => ⌜r = true ↔ EnumNumber values.val n⌝⦄ := by
  have walk (it : Iter (Str × Std.I32)) :
      ⦃⌜True⌝⦄ request.json.enum_has_value_loop it n
      ⦃⇓ r => ⌜r = true ↔ EnumNumber it.remaining n⌝⦄ := by
    have shape (items : List (Str × Std.I32)) :
        firstMatch (fun e => decide (e.2 = n)) (fun _ => true) false items = true ↔
          EnumNumber items n := by
      induction items with
      | nil => simp [firstMatch, EnumNumber]
      | cons a rest ih =>
        by_cases matchHead : a.2 = n <;> simp_all [firstMatch, EnumNumber, List.find?_cons]
    refine total_iff.mpr fun _ => ?_
    unfold request.json.enum_has_value_loop
    obtain ⟨r, run, exact⟩ := total (first_match_spec (fun e => decide (e.2 = n)) (fun _ => true) false
      (request.json.enum_has_value_loop.body n)
      (by unfold request.json.enum_has_value_loop.body; first_match_step) it) trivial
    exact ⟨r, run, exact ▸ shape _⟩
  unfold request.json.enum_has_value
  mvcgen [walk] <;> simp_all

end AuthzProof.ProtoJson
