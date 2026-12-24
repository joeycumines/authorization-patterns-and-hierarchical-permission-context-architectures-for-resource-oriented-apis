module
public import AuthzProof.ProtoJsonObjectRules
public import AuthzProof.JsonObject

/-! Composition of ordinary object members. The iterator exposes the remaining
    wire order; the seen sets are carried between members and are not output. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do

set_option linter.deprecated.syntax false

namespace AuthzProof.ProtoJson
open Triple

abbrev ObjectCursor :=
  core.slice.iter.Iter ObjectEntry × alloc.vec.Vec request.Row × alloc.vec.Vec request.json.Task ×
    alloc.vec.Vec Std.U32 × alloc.vec.Vec Str

def objectView (state : ObjectCursor) : ObjectState :=
  ⟨(state.2.1, state.2.2.1), ⟨state.2.2.2.1.val, state.2.2.2.2.val⟩⟩

private theorem ObjectFields.prepend {scalar map schema doc method row msg entry rest old next r}
    (head : ObjectMember scalar map schema doc method row msg entry old (.Ok next))
    (tail : ObjectFields scalar map schema doc method row msg rest next r) :
    ObjectFields scalar map schema doc method row msg (entry :: rest) old r := by
  cases r with
  | Ok out =>
    obtain ⟨seen, walk⟩ := tail
    exact ⟨seen, .continued head walk⟩
  | Err err => exact .continued head tail

def ObjectStep (scalar : ScalarReading) (map : MapReading) (schema : descriptor.schema.Schema)
    (doc : json.Document) (method : descriptor.Method) (row : Std.Usize) (msg : descriptor.schema.Message)
    (live : ObjectCursor → Prop) (state : ObjectCursor) : ControlFlow ObjectCursor FieldReturns → Prop
  | .cont next => live next ∧ ∃ entry, state.1.remaining = entry :: next.1.remaining ∧
      ObjectMember scalar map schema doc method row msg entry (objectView state) (.Ok (objectView next))
  | .done result =>
      ObjectFields scalar map schema doc method row msg state.1.remaining (objectView state) (FieldReport result)

def ObjectBodySound (scalar : ScalarReading) (map : MapReading) (schema : descriptor.schema.Schema)
    (doc : json.Document) (method : descriptor.Method) (row : Std.Usize) (msg : descriptor.schema.Message)
    (live : ObjectCursor → Prop) : Prop :=
  ∀ state : ObjectCursor, live state →
    ⦃⌜True⌝⦄ request.json.decode_object_fields_loop.body schema.extension_package schema.tags
      schema.core_client schema.files schema.messages schema.enums schema.services schema.extensions schema.file_names schema.symbols schema.links schema.annotators
      method doc row msg state.1 state.2.1 state.2.2.1 state.2.2.2.1 state.2.2.2.2
    ⦃⇓? flow => ⌜ObjectStep scalar map schema doc method row msg live state flow⌝⦄

theorem object_walk_sound (scalar : ScalarReading) (map : MapReading) (schema : descriptor.schema.Schema)
    (doc : json.Document) (method : descriptor.Method) (row : Std.Usize) (msg : descriptor.schema.Message)
    (live : ObjectCursor → Prop) (step : ObjectBodySound scalar map schema doc method row msg live)
    (state : ObjectCursor) (start : live state) :
    ⦃⌜True⌝⦄ request.json.decode_object_fields_loop state.1 schema.extension_package schema.tags
      schema.core_client schema.files schema.messages schema.enums schema.services schema.extensions schema.file_names schema.symbols schema.links schema.annotators
      method doc state.2.1 state.2.2.1 row msg state.2.2.2.1 state.2.2.2.2
    ⦃⇓? r => ⌜ObjectFields scalar map schema doc method row msg state.1.remaining (objectView state) (FieldReport r)⌝⦄ := by
  let body := fun (t : ObjectCursor) =>
    request.json.decode_object_fields_loop.body schema.extension_package schema.tags schema.core_client
      schema.files schema.messages schema.enums schema.services schema.extensions schema.file_names schema.symbols schema.links schema.annotators method doc row msg
      t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2
  have finite {origin count a} (run : Runs body origin count a) : live origin →
      ∀ r, a = .ok r →
        ObjectFields scalar map schema doc method row msg origin.1.remaining (objectView origin) (FieldReport r) := by
    induction run with
    | done run =>
      intro valid r eq
      cases eq
      exact of_ok (step _ valid) trivial run
    | fail _ => intro _ _ e; cases e
    | cont run _ ih =>
      intro valid r eq
      obtain ⟨next, entry, rest, current⟩ := of_ok (step _ valid) trivial run
      rw [rest]
      exact .prepend current (ih next r eq)
  refine partial_iff.mpr fun _ r run => ?_
  obtain ⟨_, _, trace⟩ := iterate_sound (body := body) (x := state) run (by intro h; cases h)
  exact finite trace start r rfl

theorem object_walk_iff (scalar : ScalarReading) (map : MapReading) (schema : descriptor.schema.Schema)
    (doc : json.Document) (method : descriptor.Method) (row : Std.Usize) (msg : descriptor.schema.Message)
    (live : ObjectCursor → Prop) (step : ObjectBodySound scalar map schema doc method row msg live)
    (scalarUnique : ScalarDeterministic scalar) (mapUnique : MapDeterministic map)
    (state : ObjectCursor) (start : live state) (r : Answer RowsAndWork wire.DecodeError)
    (returns : ⦃⌜True⌝⦄ request.json.decode_object_fields_loop state.1 schema.extension_package schema.tags
      schema.core_client schema.files schema.messages schema.enums schema.services schema.extensions schema.file_names schema.symbols schema.links schema.annotators
      method doc state.2.1 state.2.2.1 row msg state.2.2.2.1 state.2.2.2.2 ⦃⇓ _ => ⌜True⌝⦄) :
    (∃ o, request.json.decode_object_fields_loop state.1 schema.extension_package schema.tags
      schema.core_client schema.files schema.messages schema.enums schema.services schema.extensions schema.file_names schema.symbols schema.links schema.annotators
      method doc state.2.1 state.2.2.1 row msg state.2.2.2.1 state.2.2.2.2 = .ok o ∧
      FieldReport o = r) ↔
    ObjectFields scalar map schema doc method row msg state.1.remaining (objectView state) r := by
  obtain ⟨actual, run, _⟩ := total returns trivial
  have meaning := of_ok (object_walk_sound scalar map schema doc method row msg live step state start) trivial run
  constructor
  · rintro ⟨o, execution, equals⟩
    have same := Result.ok.inj (run.symm.trans execution)
    subst o
    exact equals ▸ meaning
  · intro expected
    exact ⟨actual, run, ObjectFields.unique scalarUnique mapUnique meaning expected⟩

end AuthzProof.ProtoJson
