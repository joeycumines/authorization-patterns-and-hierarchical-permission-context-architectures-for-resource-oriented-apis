module
public import AuthzProof.RequestJsonValues

/-! How the JSON decoder writes fields and array items into rows. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do

set_option linter.deprecated.syntax false

namespace AuthzProof.RequestJsonRows
open Triple RequestPaths RequestTree RequestJsonValues

attribute [local spec] decode_scalar_spec

/-! Helpers whose answers do not affect which rows are referred to. -/

@[local spec] theorem oneof_clone_any (o : Option Str) :
    ⦃⌜True⌝⦄ core.option.Option.clone alloc.string.CloneString o ⦃⇓? _ => ⌜True⌝⦄ := any _
@[local spec] theorem clone_any (v : alloc.vec.Vec Std.U8) :
    ⦃⌜True⌝⦄ alloc.vec.CloneVec.clone core.clone.CloneU8 v ⦃⇓? _ => ⌜True⌝⦄ := any _
@[local spec] theorem str_eq_any (t s) : ⦃⌜True⌝⦄ Str.eq t s ⦃⇓? _ => ⌜True⌝⦄ := any _
@[local spec] theorem item_limit_any (m r f) : ⦃⌜True⌝⦄ request.Method.item_limit m r f ⦃⇓? _ => ⌜True⌝⦄ := any _
@[local spec] theorem message_field_any (m n) :
    ⦃⌜True⌝⦄ descriptor.schema.Message.field m n ⦃⇓? _ => ⌜True⌝⦄ := any _
@[local spec] theorem message_id_any (s n) : ⦃⌜True⌝⦄ request.json.message_id s n ⦃⇓? _ => ⌜True⌝⦄ := any _
@[local spec] theorem overflows_any (b) :
    ⦃⌜True⌝⦄ request.json.json_number_overflows_double b ⦃⇓? _ => ⌜True⌝⦄ := any _
@[local spec] theorem null_present_any (c) : ⦃⌜True⌝⦄ request.json.is_null_present c ⦃⇓? _ => ⌜True⌝⦄ := any _
@[local spec] theorem resolve_column_any (c n) : ⦃⌜True⌝⦄ request.json.resolve_column c n ⦃⇓? _ => ⌜True⌝⦄ := any _
@[local spec] theorem field_present_any (c v ns gs) :
    ⦃⌜True⌝⦄ request.json.field_present c v ns gs ⦃⇓? _ => ⌜True⌝⦄ := any _
@[local spec] theorem classify_any (n) : ⦃⌜True⌝⦄ request.json.classify_wkt n ⦃⇓? _ => ⌜True⌝⦄ := any _
@[local spec] theorem timestamp_any (b) : ⦃⌜True⌝⦄ json.scalar.parse_timestamp b ⦃⇓? _ => ⌜True⌝⦄ := any _
@[local spec] theorem duration_any (b) : ⦃⌜True⌝⦄ json.scalar.parse_duration b ⦃⇓? _ => ⌜True⌝⦄ := any _
@[local spec] theorem mask_any (b) : ⦃⌜True⌝⦄ request.json.parse_field_mask b ⦃⇓? _ => ⌜True⌝⦄ := any _
@[local spec] theorem find_any_type_any (d e) : ⦃⌜True⌝⦄ request.json.find_any_type d e ⦃⇓? _ => ⌜True⌝⦄ := any _
@[local spec] theorem rsplit_any (b) : ⦃⌜True⌝⦄ request.json.rsplit_slash b ⦃⇓? _ => ⌜True⌝⦄ := any _
@[local spec] theorem arm_name_any (v) : ⦃⌜True⌝⦄ request.json.value_arm_name v ⦃⇓? _ => ⌜True⌝⦄ := any _
@[local spec] theorem split_any (s : Slice Std.U8) (i) : ⦃⌜True⌝⦄ core.slice.Slice.split_at s i ⦃⇓? _ => ⌜True⌝⦄ := any _
@[local spec] theorem owned_utf8_any (s : alloc.vec.Vec Std.U8) :
    ⦃⌜True⌝⦄ alloc.string.String.from_utf8 s ⦃⇓? _ => ⌜True⌝⦄ := any _
@[local spec] theorem parse_any (b) : ⦃⌜True⌝⦄ json.parse b false ⦃⇓? _ => ⌜True⌝⦄ := any _
@[local spec] theorem map_error_any (e) : ⦃⌜True⌝⦄ request.json.map_json_error e ⦃⇓? _ => ⌜True⌝⦄ := any _

/-! ## Rows -/

section
variable {a : request.Row} {m : request.Field × (request.Field → alloc.vec.Vec request.Field)} {i : Nat}
  {g : request.Field} {u : Bool}

/-- Writing back a field with one more value adds only that value's reference. -/
theorem put_push (h : a.fields.val[i]? = some m.1 ∧ ∀ y, (m.2 y).val = a.fields.val.set i y)
    {v} (e : g.values.val = m.1.values.val ++ [v]) (x) :
    inRow ⟨m.2 g, u⟩ x ≤ inRow a x + refers v x := by
  have := inRow_set (s := ⟨m.2 g, u⟩) h.1 (h.2 g) x; have := inField_push e x; omega

theorem put_same (h : a.fields.val[i]? = some m.1 ∧ ∀ y, (m.2 y).val = a.fields.val.set i y)
    (e : g.values = m.1.values) (x) : inRow ⟨m.2 g, u⟩ x ≤ inRow a x := by
  have := inRow_set (s := ⟨m.2 g, u⟩) h.1 (h.2 g) x; have := inField_same (f := m.1) (g := g) (by rw [e]) x; omega
end

@[local spec] theorem push_field_spec (r : request.Row) (c v p) :
    ⦃⌜True⌝⦄ request.json.push_field r c v p ⦃⇓? o => ⌜∀ x, inRow o x ≤ inRow r x + refers v x⌝⦄ := by
  have walk := loop_partial (body := fun i => request.json.push_field_loop.body r c v p i)
    (fun _ => True)
    (fun o : alloc.vec.Vec request.Field × Bool => ∀ x, inRow ⟨o.1, o.2⟩ x ≤ inRow r x + refers v x)
    (by
      intro i _
      unfold request.json.push_field_loop.body
      returned
      · rename_i one _ new _ two _ _ _ _ three
        intro x
        refine Nat.le_trans (put_same (a := ⟨_, r.unknown⟩) three ?_ x) ?_
        · rfl
        refine Nat.le_trans (put_same (a := ⟨_, r.unknown⟩) two ?_ x) ?_
        · rfl
        exact put_push (a := r) one new x
      · rename_i one _ new _ two _ _ _
        intro x
        refine Nat.le_trans (put_same (a := ⟨_, r.unknown⟩) two ?_ x) ?_
        · rfl
        exact put_push (a := r) one new x
      · rename_i vs new _ _ e
        intro x
        rw [inRow_push (r := r) (s := ⟨_, r.unknown⟩) e x,
          inField_values (vs := [v]) (by simpa using new) x]
        refine Nat.le_of_eq (congrArg _ ?_)
        simp only [refers]; cases e : child v <;> simp [e])
    ⟨0, by decide⟩ trivial
  unfold request.json.push_field request.json.push_field_loop
  returned [walk]

theorem inField_plain {f : request.Field} (plain : ∀ v ∈ f.values.val, Plain v) (x) : inField f x = 0 := by
  rw [inField, List.count_eq_zero, children, List.mem_filterMap]
  rintro ⟨v, hv, e⟩
  have := plain v hv x
  simp [refers, e] at this

@[local spec] theorem push_synthetic_spec (r : request.Row) (n vs p)
    (plain : ∀ v ∈ vs.val, Plain v) : ⦃⌜True⌝⦄ request.json.push_synthetic_field r n vs p
    ⦃⇓? o => ⌜∀ x, inRow o x ≤ inRow r x⌝⦄ := by
  unfold request.json.push_synthetic_field
  returned
  rename_i e
  intro x
  have := inRow_push (r := r) (s := ⟨_, r.unknown⟩) e x
  rw [inField_plain plain] at this; exact Nat.le_of_eq this

@[local spec] theorem push_synthetic_text_spec (r : request.Row) (n vs p) :
    ⦃⌜True⌝⦄ request.json.push_synthetic_text_field r n vs p
    ⦃⇓? o => ⌜∀ v, vs.val = [v] → ∀ x, inRow o x ≤ inRow r x + refers v x⌝⦄ := by
  unfold request.json.push_synthetic_text_field
  returned
  rename_i e
  intro v one x
  rw [inRow_push (r := r) (s := ⟨_, r.unknown⟩) e x, inField_values (vs := [v]) one x]
  refine Nat.le_of_eq (congrArg _ ?_)
  simp only [refers]; cases e : child v <;> simp [e]

/-! ## Messages -/

/-- What every step over a message keeps. -/
abbrev Keeps {α β : Type} (o : α × alloc.vec.Vec request.Row × β) : Prop := Once o.2.1.val

@[local spec] theorem array_items_spec (s d) (rows : alloc.vec.Vec request.Row) (w r c m i l)
    (once : Once rows.val) : ⦃⌜True⌝⦄ request.json.decode_array_items s d rows w r c m i l
    ⦃⇓? o => ⌜Keeps o⌝⦄ := by
  have make := @make_back
  have keep := @keep_back
  have refer := @refer_back
  have walk : ∀ iter, ⦃⌜True⌝⦄ request.json.decode_array_items_loop iter s d rows w r c m
      ⦃⇓? o => ⌜Keeps o⌝⦄ := fun iter => loop_partial
    (body := fun (t : core.slice.iter.Iter Std.Usize × alloc.vec.Vec request.Row ×
        alloc.vec.Vec request.json.Task × Option Std.Usize) =>
      request.json.decode_array_items_loop.body s d r c t.1 t.2.1 t.2.2.1 t.2.2.2)
    (fun t => Once t.2.1.val) Keeps
    (by
      rintro ⟨iter, rows, w, m⟩ inv
      dsimp only at inv ⊢
      unfold request.json.decode_array_items_loop.body
      returned <;> grind [Plain])
    (iter, rows, w, m) once
  unfold request.json.decode_array_items
  returned [walk]

end AuthzProof.RequestJsonRows
