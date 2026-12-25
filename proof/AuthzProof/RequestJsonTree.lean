module
public import AuthzProof.RequestJsonMap

/-! Every message the JSON decoder accepts is a tree.

    These laws say what holds of an accepted message. That the decoder always
    returns is a separate result. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do

set_option linter.deprecated.syntax false

namespace AuthzProof.RequestJsonTree
open Triple RequestPaths RequestTree RequestJsonValues RequestJsonRows RequestJsonMap

attribute [local spec] decode_scalar_spec push_field_spec push_synthetic_spec push_synthetic_text_spec array_items_spec
attribute [local spec] oneof_clone_any clone_any RequestJsonRows.str_eq_any item_limit_any message_field_any
  message_id_any overflows_any null_present_any resolve_column_any field_present_any classify_any
  timestamp_any duration_any mask_any find_any_type_any rsplit_any arm_name_any split_any parse_any
  map_error_any owned_utf8_any
attribute [local spec] map_entries_spec

macro "plain" : tactic => `(tactic| first
  | exact plain_word _
  | exact plain_bytes _
  | grind)

/-- Writing a plain value back. -/
theorem plain_back {rows : alloc.vec.Vec request.Row} (once : Once rows.val) {i : Nat}
    {m : request.Row × (request.Row → alloc.vec.Vec request.Row)}
    (h : rows.val[i]? = some m.1 ∧ ∀ y, (m.2 y).val = rows.val.set i y) {s : request.Row} {v}
    (le : ∀ x, inRow s x ≤ inRow m.1 x + refers v x) (plain : Plain v) : Once (m.2 s).val :=
  (keep_back once h fun x => by have := le x; rw [plain x] at this; exact this).1

/-- A row that points at no other, linked to its parent. -/
theorem held_row {rows : alloc.vec.Vec request.Row} (once : Once rows.val) {r : request.Row}
    (none : ∀ x, inRow r x = 0) {grown : alloc.vec.Vec request.Row} (g : grown.val = rows.val ++ [r])
    {i : Nat} {m : request.Row × (request.Row → alloc.vec.Vec request.Row)}
    (h : grown.val[i]? = some m.1 ∧ ∀ y, (m.2 y).val = grown.val.set i y)
    {s : request.Row} {c : Std.Usize} (new : c = rows.len)
    (le : ∀ x, inRow s x ≤ inRow m.1 x + refers (.Message c) x) : Once (m.2 s).val := by
  subst new
  have ⟨o, f, _⟩ := add_back once none g
  exact (refer_back o f h le).1

/-- A child row, linked to its parent. -/
theorem child_row {rows : alloc.vec.Vec request.Row} (once : Once rows.val) {r : request.Row}
    (none : r.fields.val = []) {grown : alloc.vec.Vec request.Row} (g : grown.val = rows.val ++ [r])
    {i : Nat} {m : request.Row × (request.Row → alloc.vec.Vec request.Row)}
    (h : grown.val[i]? = some m.1 ∧ ∀ y, (m.2 y).val = grown.val.set i y)
    {s : request.Row} {c : Std.Usize} (new : c = rows.len)
    (le : ∀ x, inRow s x ≤ inRow m.1 x + refers (.Message c) x) : Once (m.2 s).val := held_row once (inRow_empty none) g h new le

set_option maxHeartbeats 0 in
@[local spec] theorem object_fields_spec (s m d) (rows : alloc.vec.Vec request.Row) (w i r es)
    (once : Once rows.val) : ⦃⌜True⌝⦄ request.json.decode_object_fields s m d rows w i r es
    ⦃⇓? o => ⌜Keeps o⌝⦄ := by
  have walk : ∀ iter msg a b, ⦃⌜True⌝⦄ request.json.decode_object_fields_loop iter s.extension_package s.tags s.core_client s.files s.messages
      s.enums s.services s.extensions s.file_names s.symbols s.links s.annotators m d rows w r msg a b ⦃⇓? o => ⌜Keeps o⌝⦄ :=
    fun iter msg a b => loop_partial
    (body := fun (t : core.slice.iter.Iter (Str × Std.Usize) × alloc.vec.Vec request.Row ×
        alloc.vec.Vec request.json.Task × alloc.vec.Vec Std.U32 × alloc.vec.Vec Str) =>
      request.json.decode_object_fields_loop.body s.extension_package s.tags s.core_client s.files s.messages s.enums s.services s.extensions s.file_names s.symbols s.links s.annotators
        m d r msg t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)
    (fun t => Once t.2.1.val) Keeps
    (by
      rintro ⟨iter, rows, w, a, b⟩ inv
      dsimp only at inv ⊢
      unfold request.json.decode_object_fields_loop.body
      returned [field_present_any]
      all_goals first
        | with_reducible assumption
        | (apply child_row inv
           case h => with_reducible assumption
           case le => with_reducible assumption
           case g => with_reducible assumption
           case none => rfl
           case new => rfl)
        | (apply plain_back inv
           case h => with_reducible assumption
           case le => with_reducible assumption
           case plain => plain)
)
    (iter, rows, w, a, b) once
  unfold request.json.decode_object_fields
  returned [walk]

@[local spec] theorem mask_values_spec (iter vs) (plain : ∀ v ∈ vs.val, Plain v) :
    ⦃⌜True⌝⦄ request.json.decode_task_loop iter vs ⦃⇓? o => ⌜∀ v ∈ o.val, Plain v⌝⦄ := by
  exact loop_partial
    (body := fun (t : core.slice.iter.Iter (alloc.vec.Vec Std.U8) × alloc.vec.Vec request.Value) =>
      request.json.decode_task_loop.body t.1 t.2)
    (fun t => ∀ v ∈ t.2.val, Plain v) (fun o => ∀ v ∈ o.val, Plain v)
    (by
      rintro ⟨iter, vs⟩ inv
      dsimp only at inv ⊢
      unfold request.json.decode_task_loop.body
      returned <;> grind)
    (iter, vs) plain

@[local spec] theorem container_row_spec (n p) :
    ⦃⌜True⌝⦄ request.json.container_row n p ⦃⇓? o => ⌜∀ x, inRow o x = 0⌝⦄ := by
  unfold request.json.container_row request.json.push_container_field
  returned <;> grind [Plain]

set_option maxHeartbeats 4000000 in
@[local spec] theorem task_spec (s m d) (rows : alloc.vec.Vec request.Row) (w t)
    (once : Once rows.val) : ⦃⌜True⌝⦄ request.json.decode_task s m d rows w t
    ⦃⇓? o => ⌜Keeps o⌝⦄ := by
  unfold request.json.decode_task request.json.push_container_field
  have keep := @keep_back
  have plain : ∀ vs : List request.Value, (∃ v, vs = [v] ∧ Plain v) → ∀ v ∈ vs, Plain v := by
    rintro _ ⟨v, rfl, h⟩ w hw; simp at hw; exact hw ▸ h
  returned
  all_goals first
    | assumption
    | (apply held_row once
       case h => with_reducible assumption
       case g => with_reducible assumption
       case none => with_reducible assumption
       case new => rfl
       case le => apply_assumption; simp [*])
    | (apply plain_back once
       case h => with_reducible assumption
       case plain => exact plain_word _
       case le => apply_assumption; simp [*])
    | grind [Plain]

/-- **Invariant.** Every message the JSON decoder accepts is a tree. -/
theorem decode_tree {schema : descriptor.schema.Schema} {method : descriptor.Method}
    {bytes : Slice Std.U8} {m : request.Message}
    (accepted : request.json.decode schema method bytes = .ok (.Ok m)) : Tree m := by
  have walk : ∀ (nodes) (root) (rows : alloc.vec.Vec request.Row) (w), Once rows.val →
      ⦃⌜True⌝⦄ request.json.decode_loop schema method.rpc method.input method.disposition
        method.effect method.requirements method.address method.batch method.item_filter
        method.server_streaming method.writer nodes root rows w ⟨0, by decide⟩
      ⦃⇓? r => ⌜∀ m, r = .Ok m → Once m.rows.val⌝⦄ := by
    intro nodes root rows w start
    exact loop_partial
      (body := fun (t : alloc.vec.Vec request.Row × alloc.vec.Vec request.json.Task × Std.Usize) =>
        request.json.decode_loop.body schema method.rpc method.input method.disposition
          method.effect method.requirements method.address method.batch method.item_filter
          method.server_streaming method.writer nodes root t.1 t.2.1 t.2.2)
      (fun t => Once t.1.val) (fun r => ∀ m, r = .Ok m → Once m.rows.val)
      (by
        rintro ⟨rows, w, i⟩ inv
        dsimp only at inv ⊢
        unfold request.json.decode_loop.body
        returned <;> grind)
      (rows, w, ⟨0, by decide⟩) start
  have all : ⦃⌜True⌝⦄ request.json.decode schema method bytes
      ⦃⇓? r => ⌜∀ m, r = .Ok m → Once m.rows.val⌝⦄ := by
    have first := @Once.first
    unfold request.json.decode
    returned [walk] <;> grind
  exact (partial_iff.mp all trivial _ accepted m rfl).tree

#print axioms decode_tree

end AuthzProof.RequestJsonTree
