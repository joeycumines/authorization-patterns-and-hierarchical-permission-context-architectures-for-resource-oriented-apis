module
public import AuthzProof.RequestTree
public import AuthzProof.RequestBinaryBound

/-! Every message the binary decoder accepts is a tree.

    `RequestBinaryBound` proves the decoder returns on every input, so these
    laws need only say what holds of the values it returns. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do

set_option linter.deprecated.syntax false

namespace AuthzProof.RequestBinaryTree
open Triple RequestPaths RequestTree

/-! Helpers whose answers do not affect which rows are referred to. -/

@[local spec] theorem recognized_any (s c n) : ⦃⌜True⌝⦄ request.binary.recognized s c n ⦃⇓? _ => ⌜True⌝⦄ := any _
@[local spec] theorem normalized_any (k n) : ⦃⌜True⌝⦄ request.binary.normalized k n ⦃⇓? _ => ⌜True⌝⦄ := any _
@[local spec] theorem word_any (b e) : ⦃⌜True⌝⦄ request.binary.word b e ⦃⇓? _ => ⌜True⌝⦄ := any _
@[local spec] theorem encoding_any (k) : ⦃⌜True⌝⦄ request.binary.encoding k ⦃⇓? _ => ⌜True⌝⦄ := any _
@[local spec] theorem message_id_any (s n) : ⦃⌜True⌝⦄ request.binary.message_id s n ⦃⇓? _ => ⌜True⌝⦄ := any _
@[local spec] theorem child_type_any (c s b) :
    ⦃⌜True⌝⦄ request.binary.Column.child_type c s b ⦃⇓? _ => ⌜True⌝⦄ := any _
@[local spec] theorem item_limit_any (m r f) : ⦃⌜True⌝⦄ request.Method.item_limit m r f ⦃⇓? _ => ⌜True⌝⦄ := any _
@[local spec] theorem message_field_any (m n) :
    ⦃⌜True⌝⦄ descriptor.schema.Message.field m n ⦃⇓? _ => ⌜True⌝⦄ := any _
@[local spec] theorem occurrence_any (b o e) : ⦃⌜True⌝⦄ request.binary.occurrence b o e ⦃⇓? _ => ⌜True⌝⦄ := any _
@[local spec] theorem split_any (s : Slice Std.U8) (i) : ⦃⌜True⌝⦄ core.slice.Slice.split_at s i ⦃⇓? _ => ⌜True⌝⦄ := any _
@[local spec] theorem oneof_clone_any (o : Option Str) :
    ⦃⌜True⌝⦄ core.option.Option.clone alloc.string.CloneString o ⦃⇓? _ => ⌜True⌝⦄ := any _
/-! ## Rows -/

@[local spec] theorem empty_spec : ⦃⌜True⌝⦄ request.binary.Row.empty ⦃⇓? r => ⌜r.fields.val = []⌝⦄ :=
  partial_iff.mpr fun _ _ e => by cases e; rfl

@[local spec] theorem slot_spec (r : request.Row) (c : descriptor.schema.Column) :
    ⦃⌜True⌝⦄ request.binary.Row.slot r c ⦃⇓? o => ⌜∀ x, inRow o.2 x ≤ inRow r x⌝⦄ := by
  have walk := loop_partial (body := fun i => request.binary.Row.slot_loop.body r c i)
    (fun _ => True)
    (fun o : Std.Usize × alloc.vec.Vec request.Field × Bool => o.2.1.val = r.fields.val ∨
      ∃ f : request.Field, f.values.val = [] ∧ o.2.1.val = r.fields.val ++ [f])
    (by
      intro i _
      unfold request.binary.Row.slot_loop.body
      returned <;> grind)
    ⟨0, by decide⟩ trivial
  unfold request.binary.Row.slot request.binary.Row.slot_loop
  mvcgen [walk]
  rename_i o h
  intro x
  rcases h with h | ⟨f, none, h⟩
  · exact Nat.le_of_eq (inRow_same h x)
  · rw [inRow_push (f := f) h, inField_empty none]; exact Nat.le_refl _

@[local spec] theorem count_spec (r : request.Row) (i n : Std.Usize) :
    ⦃⌜True⌝⦄ request.binary.Row.count r i n ⦃⇓? o => ⌜∀ x, inRow o.2 x ≤ inRow r x⌝⦄ := by
  have key : ∀ (m : request.Field × (request.Field → alloc.vec.Vec request.Field)),
      r.fields.val[i.val]? = some m.1 → (∀ y, (m.2 y).val = r.fields.val.set i.val y) →
      ∀ (g : request.Field) (u x), g.values = m.1.values → inRow ⟨m.2 g, u⟩ x = inRow r x := by
    intro m h e g u x v
    have := inRow_set (s := ⟨m.2 g, u⟩) h (e g) x
    have := inField_same (f := m.1) (g := g) (by rw [v]) x; omega
  unfold request.binary.Row.count
  returned <;> grind

@[local spec] theorem clear_siblings_spec (r : request.Row) (i : Std.Usize) (g : Str) :
    ⦃⌜True⌝⦄ request.binary.Row.clear_siblings r i g ⦃⇓? o => ⌜∀ x, inRow o x ≤ inRow r x⌝⦄ := by
  have walk := loop_partial
    (body := fun (s : request.Row × Std.Usize) =>
      request.binary.Row.clear_siblings_loop.body i g s.1 s.2)
    (fun s => ∀ x, inRow s.1 x ≤ inRow r x)
    (fun o : alloc.vec.Vec request.Field × Bool => ∀ x, inRow ⟨o.1, o.2⟩ x ≤ inRow r x)
    (by
      rintro ⟨s, j⟩ inv
      dsimp only at inv ⊢
      have key : ∀ (f a b : request.Field) (v w : alloc.vec.Vec request.Field) (u),
          s.fields.val[j.val]? = some f → v.val = s.fields.val.set j.val a → a.values.val = [] →
          w.val = v.val.set j.val b → b.values.val = [] → ∀ x, inRow ⟨w, u⟩ x ≤ inRow r x := by
        intro f a b v w u h e na e' nb x
        have hj := (List.getElem?_eq_some_iff.mp h).1
        have one := inRow_set (s := ⟨v, u⟩) h e x
        have two := inRow_set (r := ⟨v, u⟩) (s := ⟨w, u⟩) (i := j.val) (f := a)
          (by simp [e, hj]) e' x
        have := inField_empty na x; have := inField_empty nb x; have := inv x; omega
      have same : ∀ u, ∀ x, inRow ⟨s.fields, u⟩ x ≤ inRow r x := fun _ => inv
      unfold request.binary.Row.clear_siblings_loop.body
      returned <;> grind)
    (r, ⟨0, by decide⟩) (fun _ => Nat.le_refl _)
  unfold request.binary.Row.clear_siblings request.binary.Row.clear_siblings_loop
  mvcgen [walk]

@[local spec] theorem put_spec (r : request.Row) (i : Std.Usize) (c : descriptor.schema.Column)
    (v : request.Value) : ⦃⌜True⌝⦄ request.binary.Row.put r i c v
    ⦃⇓? o => ⌜∀ x, inRow o x ≤ inRow r x + refers v x⌝⦄ := by
  have key : ∀ (s : request.Row) (m : request.Field × (request.Field → alloc.vec.Vec request.Field)),
      (∀ x, inRow s x ≤ inRow r x) →
      s.fields.val[i.val]? = some m.1 → (∀ y, (m.2 y).val = s.fields.val.set i.val y) →
      ∀ (w : request.Value) (g : request.Field) (u x),
        (g.values.val = m.1.values.val ++ [w] ∨ g.values.val = [w]) →
        inRow ⟨m.2 g, u⟩ x ≤ inRow r x + refers w x := by
    intro s m le h e w g u x from_
    have a := inRow_set (s := ⟨m.2 g, u⟩) h (e g) x
    have c := le x
    rcases from_ with e | e
    · have := inField_push (f := m.1) (g := g) e x; omega
    · have := inField_push (f := { m.1 with values := alloc.vec.Vec.new _ }) (g := g) (v := w) (by simpa using e) x
      rw [inField_empty (f := { m.1 with values := _ }) (by rfl)] at this; omega
  have same : ∀ x, inRow r x ≤ inRow r x := fun _ => Nat.le_refl _
  unfold request.binary.Row.put
  returned
  all_goals intro x; apply key <;> first | assumption | grind

@[local spec] theorem numeric_spec (r : request.Row) (s c n l) :
    ⦃⌜True⌝⦄ request.binary.Row.numeric r s c n l ⦃⇓? o => ⌜∀ x, inRow o.2 x ≤ inRow r x⌝⦄ := by
  have written : ∀ (s : request.Row) (i : Std.Usize) (m : request.Field × (request.Field → alloc.vec.Vec request.Field)),
      s.fields.val[i.val]? = some m.1 → (∀ y, (m.2 y).val = s.fields.val.set i.val y) →
      ∀ (g : request.Field) (u x), g.values = m.1.values → inRow ⟨m.2 g, u⟩ x = inRow s x := by
    intro s i m h e g u x v
    have := inRow_set (s := ⟨m.2 g, u⟩) h (e g) x
    have := inField_same (f := m.1) (g := g) (by rw [v]) x; omega
  unfold request.binary.Row.numeric
  returned <;> grind

@[local spec] theorem bytes_spec (r : request.Row) (c b l) :
    ⦃⌜True⌝⦄ request.binary.Row.bytes r c b l ⦃⇓? o => ⌜∀ x, inRow o.2 x ≤ inRow r x⌝⦄ := by
  unfold request.binary.Row.bytes
  returned <;> grind

@[local spec] theorem packed_spec (r : request.Row) (s c b k l) :
    ⦃⌜True⌝⦄ request.binary.Row.packed r s c b k l ⦃⇓? o => ⌜∀ x, inRow o.2 x ≤ inRow r x⌝⦄ := by
  have walk := loop_partial
    (body := fun (t : request.Row × Std.Usize) => request.binary.Row.packed_loop.body s c b k l t.1 t.2)
    (fun t => ∀ x, inRow t.1 x ≤ inRow r x)
    (fun o : core.result.Result Unit wire.DecodeError × request.Row => ∀ x, inRow o.2 x ≤ inRow r x)
    (by
      rintro ⟨t, i⟩ inv
      dsimp only at inv ⊢
      unfold request.binary.Row.packed_loop.body
      returned <;> grind)
    (r, ⟨0, by decide⟩) (fun _ => Nat.le_refl _)
  exact walk

/-! ## The decoder -/

@[local spec] theorem skip_spec (d : request.binary.Decoder) (f i) (once : Once d.rows.val) :
    ⦃⌜True⌝⦄ request.binary.Decoder.skip d f i ⦃⇓? o => ⌜Once o.2.rows.val⌝⦄ := by
  unfold request.binary.Decoder.skip
  returned
  all_goals
    refine (keep_back once (by assumption) ?_).1
    exact fun x => Nat.le_of_eq (inRow_same rfl x)

@[local spec] theorem child_spec (d : request.binary.Decoder) (row : Std.Usize) (c l)
    (once : Once d.rows.val) :
    ⦃⌜True⌝⦄ request.binary.Decoder.child d row c l ⦃⇓? o => ⌜Once o.2.rows.val⌝⦄ := by
  have make := @make_back
  have keep := @keep_back
  have refer := @refer_back
  unfold request.binary.Decoder.child
  returned <;> grind

@[local spec] theorem nested_spec (d : request.binary.Decoder) (s p b c i l) (once : Once d.rows.val) :
    ⦃⌜True⌝⦄ request.binary.Decoder.nested d s p b c i l ⦃⇓? o => ⌜Once o.2.rows.val⌝⦄ := by
  unfold request.binary.Decoder.nested
  returned <;> grind

@[local spec] theorem consume_spec (d : request.binary.Decoder) (s m b p i) (once : Once d.rows.val) :
    ⦃⌜True⌝⦄ request.binary.Decoder.consume d s m b p i ⦃⇓? o => ⌜Once o.2.rows.val⌝⦄ := by
  have keep := @keep_back
  unfold request.binary.Decoder.consume
  returned <;> grind

/-- **Invariant.** Every message the binary decoder accepts is a tree. -/
theorem decode_tree {schema : descriptor.schema.Schema} {method : descriptor.Method}
    {bytes : Slice Std.U8} {m : request.Message}
    (accepted : request.binary.decode schema method bytes = .ok (.Ok m)) : Tree m := by
  have walk : ∀ (rows : alloc.vec.Vec request.Row) (frames : alloc.vec.Vec request.binary.Frame),
      Once rows.val → ⦃⌜True⌝⦄ request.binary.decode_loop schema method.rpc method.input
        method.disposition method.effect method.requirements method.address method.batch
        method.item_filter method.server_streaming method.writer bytes
        { rows := rows, frames := frames } ⟨0, by decide⟩
      ⦃⇓? r => ⌜∀ m, r = .Ok m → Once m.rows.val⌝⦄ := by
    intro rows frames start
    exact loop_partial
      (body := fun (s : request.binary.Decoder × Std.Usize) =>
        request.binary.decode_loop.body schema method.rpc method.input method.disposition
          method.effect method.requirements method.address method.batch method.item_filter
          method.server_streaming method.writer bytes s.1 s.2)
      (fun s => Once s.1.rows.val) (fun r => ∀ m, r = .Ok m → Once m.rows.val)
      (by
        rintro ⟨d, o⟩ inv
        dsimp only at inv ⊢
        unfold request.binary.decode_loop.body
        returned <;> grind)
      (⟨rows, frames⟩, ⟨0, by decide⟩) start
  have all : ⦃⌜True⌝⦄ request.binary.decode schema method bytes
      ⦃⇓? r => ⌜∀ m, r = .Ok m → Once m.rows.val⌝⦄ := by
    have first := @Once.first
    unfold request.binary.decode
    returned [walk] <;> grind
  exact (partial_iff.mp all trivial _ accepted m rfl).tree

end AuthzProof.RequestBinaryTree
