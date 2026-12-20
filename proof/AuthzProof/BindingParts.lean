module
public import AuthzProof.BindingReads
public import AuthzProof.Alternation

/-! What a method's bindings read: supplied names, masks, conditions, and the
    guards a write triggers. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do

set_option linter.deprecated.syntax false

namespace AuthzProof.BindingParts
open Triple RequestPaths RequestAddress GuardsTotal BindingReads

/-! ## What a method must satisfy -/

/-- The path a target names. -/
def pathOf : descriptor.Target → Option name.Text
  | .Root => none
  | .Resource p | .Parent p | .ParentOf p => some p

/-- A binding whose path is short. -/
def Bound (b : descriptor.Binding) : Prop := ∀ p, pathOf b.target = some p → p.val.length ≤ 67108864

def Key (p : descriptor.Permission) : Prop := p.key.val.length ≤ 1073741824

/-- What binding needs of a write: short names, and members that refer only to
    messages the shape has. -/
structure WriterReady (w : guards.Writer) : Prop where
  body : w.body.val.length ≤ 67108864
  binding : Bound w.binding
  named : Named w
  shape : Grounded w.shape.messages.val
  keys : ∀ g, Declared w.shape.messages.val g → Key g
  regular : Alternation.Regular w.binding.patterns.val

structure BatchReady (b : descriptor.Batch) : Prop where
  items : b.items.val.length ≤ 67108864
  parent : ∀ p, b.parent = some p → Bound p
  id : ∀ i, b.item_id = some i → i.val.length ≤ 67108864
  regular : ∀ p, b.parent = some p → Alternation.Regular p.patterns.val

structure RequirementReady (r : descriptor.Requirement) : Prop where
  binding : Bound r.binding
  key : Key r.permission
  condition : ∀ c, r.condition = some c → c.val.length ≤ 67108864
  regular : Alternation.Regular r.binding.patterns.val

/-- What binding needs of a method. Interpretation must establish it. -/
structure Ready (m : descriptor.Method) : Prop where
  requirements : ∀ r ∈ m.requirements.val, RequirementReady r
  batch : ∀ b, m.batch = some b → BatchReady b
  address : ∀ a, m.address = some a → Bound a.binding
  writer : ∀ w, m.writer = some w → WriterReady w
  few : 2 * m.requirements.val.length + (m.writer.elim 0 fun w => 4 * size w.shape.messages.val) + 2 <
    UScalarTy.Usize.size
  regular : ∀ a, m.address = some a → Alternation.Regular a.binding.patterns.val

@[spec] theorem target_path_spec (t : descriptor.Target) {Q : PostCond _ Triple.Shape} :
    ⦃Q.1 (pathOf t)⦄ descriptor.Target.path t ⦃Q⦄ := by cases t <;> exact fun h => h

@[spec] theorem standard_spec (m : descriptor.Method) (o : descriptor.Standard) :
    ⦃⌜True⌝⦄ descriptor.Method.is_standard m o ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold descriptor.Method.is_standard descriptor.Standard.Insts.CoreCmpPartialEqStandard.eq
  mvcgen

@[spec] theorem is_spec (t : name.Text) (b : Slice Std.U8) :
    ⦃⌜True⌝⦄ name.Text.is t b ⦃⇓ r => ⌜r = true ↔ t.val = b.val⌝⦄ := by
  unfold name.Text.is
  mvcgen <;> grind

theorem fits {n : Nat} (h : n ≤ 16777216) : Fits (n + 1) := by
  have : UScalarTy.Usize.size = 18446744073709551616 := rfl
  unfold Fits nameWeight; omega
grind_pattern fits => Fits (n + 1)

/-! ## Hoisted fields -/

@[spec] theorem has_hoisted_spec (names : Slice name.Text) (t : Slice Std.U8) :
    ⦃⌜True⌝⦄ request.has_hoisted_name names t ⦃⇓ _ => ⌜True⌝⦄ := by
  have len := names.bound
  have walk := loop_total (body := fun i => request.has_hoisted_name_loop.body names t i)
    (fun i => i.val ≤ names.val.length) (fun i => names.val.length - i.val) (fun _ => True)
    (by intro i hi; unfold request.has_hoisted_name_loop.body; mvcgen <;> grind)
    ⟨0, by decide⟩ (by simp) (by simp only [LoopBound.steps]; grind)
  exact walk

@[spec] theorem is_hoisted_spec (m : descriptor.Method) (n : Slice Std.U8) :
    ⦃⌜True⌝⦄ request.is_hoisted m n ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold request.is_hoisted
  mvcgen

@[spec] theorem hoisted_field_spec (m : descriptor.Method) (p : name.Text) :
    ⦃⌜p.val.length ≤ 67108864⌝⦄ request.hoisted_field m p
    ⦃⇓ r => ⌜∀ t, r = some t → t.val.length ≤ p.val.length⌝⦄ := by
  unfold request.hoisted_field
  mvcgen <;> grind

@[spec] theorem binding_container_spec (b : descriptor.Binding) :
    ⦃⌜Bound b⌝⦄ request.binding_container b ⦃⇓ t => ⌜t.val.length ≤ 67108864⌝⦄ := by
  unfold request.binding_container
  mvcgen <;> grind [Bound]

@[spec] theorem inherits_spec (m : descriptor.Method) (b : descriptor.Binding) :
    ⦃⌜True⌝⦄ request.inherits_parent m b ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold request.inherits_parent
  mvcgen

/-! ## Counts -/

@[spec] theorem empty_batch_spec (m : request.Message) (d : descriptor.Method) :
    ⦃⌜Sound m ∧ ∀ b, d.batch = some b → BatchReady b⌝⦄ request.is_empty_batch m d ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold request.is_empty_batch
  mvcgen <;> grind [BatchReady]

@[spec] theorem items_to_bind_spec (m : request.Message) (d : descriptor.Method) (c : name.Text) :
    ⦃⌜Sound m ∧ (∀ b, d.batch = some b → BatchReady b) ∧ c.val.length ≤ 67108864⌝⦄
    request.items_to_bind m d c ⦃⇓ n => ⌜n.val ≤ 268435456⌝⦄ := by
  unfold request.items_to_bind
  mvcgen <;> grind

/-! ## Masks and flags for one write -/

@[spec] theorem child_mask_spec (m : request.Message) (c : name.Text) (i : Std.Usize) :
    ⦃⌜Sound m ∧ c.val.length ≤ 67108864⌝⦄ request.item_child_mask m c i
    ⦃⇓ r => ⌜∀ p, r = some p → Paths p.val⌝⦄ := by
  unfold request.item_child_mask
  mvcgen <;> grind

@[spec] theorem child_missing_spec (m : request.Message) (c : name.Text) (i : Std.Usize) :
    ⦃⌜Sound m ∧ c.val.length ≤ 67108864⌝⦄ request.item_child_allow_missing m c i ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold request.item_child_allow_missing
  mvcgen <;> grind

@[spec] theorem hoisted_mask_spec (m : request.Message) (d : descriptor.Method) :
    ⦃⌜Sound m⌝⦄ request.hoisted_mask m d ⦃⇓ r => ⌜∀ p, r = some p → Paths p.val⌝⦄ := by
  unfold request.hoisted_mask
  mvcgen <;> grind

theorem Paths.short {l} (h : Paths l) : Short l := fun t ht => by
  have := h t ht
  have : UScalarTy.Usize.size = 18446744073709551616 := rfl
  omega

@[spec] theorem writer_masks_spec (m : request.Message) (d : descriptor.Method) (w : guards.Writer) (i : Std.Usize) :
    ⦃⌜Sound m ∧ w.body.val.length ≤ 67108864⌝⦄ request.writer_masks m d w i
    ⦃⇓ r => ⌜∀ p ∈ r.val, Short p.val⌝⦄ := by
  have size := big
  have none : (alloc.vec.Vec.new (alloc.vec.Vec name.Text)).val = [] := rfl
  unfold request.writer_masks
  mvcgen <;> grind [Paths.short]

@[spec] theorem writer_upsert_spec (m : request.Message) (d : descriptor.Method) (w : guards.Writer) (i : Std.Usize) :
    ⦃⌜Sound m ∧ w.body.val.length ≤ 67108864⌝⦄ request.writer_upsert m d w i ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold request.writer_upsert
  mvcgen <;> grind

@[spec] theorem writer_count_spec (m : request.Message) (d : descriptor.Method) (w : guards.Writer) :
    ⦃⌜Sound m ∧ (∀ b, d.batch = some b → BatchReady b) ∧ w.body.val.length ≤ 67108864⌝⦄
    request.writer_item_count m d w
    ⦃⇓ n => ⌜n.val ≤ 268435456 ∧ (w.binding.per_item = false → n.val = 1)⌝⦄ := by
  unfold request.writer_item_count
  mvcgen <;> grind

/-! ## The resource a write names -/

@[spec] theorem resource_row_spec (m : request.Message) (w : guards.Writer) (i : Std.Usize) :
    ⦃⌜Sound m ∧ w.body.val.length ≤ 67108864⌝⦄ request.resource_row m w i
    ⦃⇓ r => ⌜∀ x, r = some x → Under m x⌝⦄ := by
  refine total_iff.mpr fun ⟨sound, short⟩ => total (P := True) ?_ trivial
  have size := big
  have one (segments : alloc.vec.Vec request.Segment) (few : segments.val.length ≤ 67108865) (start : Std.Usize) (under : Under m start) := loop_total
    (body := fun (s : Std.Usize × Std.Usize) => request.resource_row_loop0.body m segments s.1 s.2)
    (fun s => Under m s.1 ∧ s.2.val ≤ segments.val.length) (fun s => segments.val.length - s.2.val)
    (fun r => ∀ x, r = some x → Under m x)
    (by
      rintro ⟨row, i⟩ ⟨under, hi⟩
      have len := segments.bound
      dsimp only at under hi ⊢
      unfold request.resource_row_loop0.body
      mvcgen <;> grind [Held])
    (start, ⟨0, by decide⟩) ⟨under, by simp⟩
    (by simp only [LoopBound.steps]; grind)
  have two (segments : alloc.vec.Vec request.Segment) (few : segments.val.length ≤ 67108865) (start : Std.Usize) (under : Under m start) := loop_total
    (body := fun (s : Std.Usize × Std.Usize) => request.resource_row_loop1.body m segments s.1 s.2)
    (fun s => Under m s.1 ∧ s.2.val ≤ segments.val.length) (fun s => segments.val.length - s.2.val)
    (fun r => ∀ x, r = some x → Under m x)
    (by
      rintro ⟨row, i⟩ ⟨under, hi⟩
      have len := segments.bound
      dsimp only at under hi ⊢
      unfold request.resource_row_loop1.body
      mvcgen <;> grind [Held])
    (start, ⟨0, by decide⟩) ⟨under, by simp⟩
    (by simp only [LoopBound.steps]; grind)
  unfold request.resource_row request.resource_row_loop0 request.resource_row_loop1
  mvcgen [one, two] <;> grind

@[spec] theorem writer_selection_spec (m : request.Message) (d : descriptor.Method) (w : guards.Writer) (i : Std.Usize) :
    ⦃⌜Sound m ∧ WriterReady w⌝⦄ request.writer_selection m d w i ⦃⇓ s => ⌜Fitting s⌝⦄ := by
  have empty : Short (alloc.vec.Vec.new name.Text).val := by simp [Short]
  unfold request.writer_selection
  mvcgen <;> grind [WriterReady, Fitting]

/-! ## Names supplied for one item -/

@[spec] theorem item_values_spec (m : request.Message) (d : descriptor.Method) (b : descriptor.Binding)
    (c : name.Text) (i : Std.Usize) (p : name.Text) :
    ⦃⌜Sound m ∧ c.val.length ≤ 67108864 ∧ p.val.length ≤ 67108864⌝⦄ request.item_values m d b c i p
    ⦃⇓ r => ⌜(r.val.length = 1 ∨ r.val.length = 2) ∧ ∀ t ∈ r.val, t.val.length ≤ 16777216⌝⦄ := by
  have size := big
  have none : (alloc.vec.Vec.new name.Text).val = [] := rfl
  unfold request.item_values
  mvcgen <;> grind

@[spec] theorem writer_names_spec (m : request.Message) (d : descriptor.Method) (w : guards.Writer) (i : Std.Usize) :
    ⦃⌜Sound m ∧ WriterReady w⌝⦄ request.writer_names m d w i
    ⦃⇓ r => ⌜(r.val.length = 1 ∨ w.binding.per_item = true ∧ r.val.length = 2) ∧ ∀ t ∈ r.val, t.val.length ≤ 16777216⌝⦄ := by
  have size := big
  have none : (alloc.vec.Vec.new name.Text).val = [] := rfl
  unfold request.writer_names
  mvcgen <;> grind [WriterReady, Bound, pathOf]

/-- A check made for a permission, from a name the request supplied. -/
def Fresh (p : descriptor.Permission) (c : request.Check) : Prop :=
  c.permission = p ∧ c.reported = p.key ∧ c.supplied.val.length ≤ 16777216

@[spec] theorem collect_permission_spec (m : request.Message) (b : descriptor.Binding) (p : descriptor.Permission)
    (aliases : Slice alias.Alias) :
    ⦃⌜Sound m ∧ Bound b ∧ Aliases aliases.val⌝⦄ request.collect_permission m b p aliases
    ⦃⇓ c => ⌜Fresh p c⌝⦄ := by
  unfold request.collect_permission
  mvcgen <;> grind [Bound, pathOf, Fresh, Made]

/-! ## Conditions -/

@[spec] theorem item_rows_spec (m : request.Message) (start : Std.Usize) (segments : Slice request.Segment) :
    ⦃⌜Sound m ∧ start.val < m.rows.val.length ∧ segments.val.length + 1 < UScalarTy.Usize.size⌝⦄
    request.item_rows_for_path m start segments ⦃⇓ r => ⌜∀ x ∈ r.val, x.val < m.rows.val.length⌝⦄ := by
  refine total_iff.mpr fun ⟨sound, inside, room⟩ => total (P := True) ?_ trivial
  have size := big
  have walk (cur : alloc.vec.Vec Std.Usize) (rows : Rows m cur.val) := loop_total
    (body := fun (s : alloc.vec.Vec Std.Usize × Std.Usize) =>
      request.item_rows_for_path_loop.body m segments s.1 s.2)
    (fun s => Rows m s.1.val ∧ s.2.val ≤ segments.val.length) (fun s => segments.val.length - s.2.val)
    (fun r => ∀ x ∈ r.val, x.val < m.rows.val.length)
    (by
      rintro ⟨rows, i⟩ ⟨good, hi⟩
      dsimp only at good hi ⊢
      unfold request.item_rows_for_path_loop.body
      mvcgen <;> grind)
    (cur, ⟨0, by decide⟩) ⟨rows, by simp⟩ (by simp only [LoopBound.steps]; grind)
  have one : ∀ v : alloc.vec.Vec Std.Usize, v.val = (alloc.vec.Vec.new Std.Usize).val ++ [start] → Rows m v.val := by
    intro v e; rw [e]; exact ⟨by simpa using inside, by simp⟩
  have none : (alloc.vec.Vec.new Std.Usize).val = [] := rfl
  unfold request.item_rows_for_path request.item_rows_for_path_loop
  mvcgen [walk] <;> grind

@[spec] theorem condition_true_spec (m : request.Message) (start : Std.Usize) (p : name.Text) :
    ⦃⌜Sound m ∧ Under m start ∧ p.val.length ≤ 67108864⌝⦄ request.condition_true m start p ⦃⇓ _ => ⌜True⌝⦄ := by
  refine total_iff.mpr fun ⟨sound, under, short⟩ => total (P := True) ?_ trivial
  have size := big
  have some_part : ∀ l : List request.Segment, ¬l.isEmpty = true → 0 < l.length := by intro l; cases l <;> simp
  have walk (segments : alloc.vec.Vec request.Segment) (part : 0 < segments.val.length)
      (rows : alloc.vec.Vec Std.Usize) (inside : ∀ x ∈ rows.val, x.val < m.rows.val.length) := loop_total
    (body := fun it => request.condition_true_loop.body m segments it)
    (fun it => ∀ x ∈ it.remaining, x.val < m.rows.val.length) (fun it => it.remaining.length) (fun _ => True)
    (by
      intro it inside
      have len := segments.bound
      unfold request.condition_true_loop.body
      mvcgen <;> grind)
    ⟨rows.deref.val⟩ inside (Nat.lt_succ_self _)
  unfold request.condition_true request.condition_true_loop
  mvcgen [walk] <;> grind

@[spec] theorem condition_active_spec (m : request.Message) (d : descriptor.Method) (p : name.Text) (i : Std.Usize) :
    ⦃⌜Sound m ∧ p.val.length ≤ 67108864⌝⦄ request.condition_active m d p i ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold request.condition_active
  mvcgen <;> grind

@[spec] theorem requirement_active_spec (m : request.Message) (d : descriptor.Method) (r : descriptor.Requirement)
    (i : Std.Usize) :
    ⦃⌜Sound m ∧ RequirementReady r⌝⦄ request.requirement_active m d r i ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold request.requirement_active
  mvcgen <;> grind [RequirementReady]

/-! ## Agreement between a batch and its items -/

@[spec] theorem all_texts_spec (l r : Slice name.Text) :
    ⦃⌜True⌝⦄ request.all_texts_in l r ⦃⇓ _ => ⌜True⌝⦄ := by
  have len := l.bound
  have walk := loop_total (body := fun i => request.all_texts_in_loop.body l r i)
    (fun i => i.val ≤ l.val.length) (fun i => l.val.length - i.val) (fun _ => True)
    (by intro i hi; unfold request.all_texts_in_loop.body; mvcgen <;> grind)
    ⟨0, by decide⟩ (by simp) (by simp only [LoopBound.steps]; grind)
  exact walk

@[spec] theorem masks_agree_spec (l r : Slice name.Text) :
    ⦃⌜True⌝⦄ request.masks_agree l r ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold request.masks_agree
  mvcgen

@[spec] theorem same_value_spec (a b : request.Value) :
    ⦃⌜True⌝⦄ request.same_value a b ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold request.same_value
  mvcgen

@[spec] theorem same_values_spec (l r : Slice request.Value) :
    ⦃⌜True⌝⦄ request.same_values l r ⦃⇓ _ => ⌜True⌝⦄ := by
  have len := l.bound
  have walk (same : l.val.length = r.val.length) := loop_total (body := fun i => request.same_values_loop.body l r i)
    (fun i => i.val ≤ l.val.length) (fun i => l.val.length - i.val) (fun _ => True)
    (by intro i hi; unfold request.same_values_loop.body; mvcgen <;> grind)
    ⟨0, by decide⟩ (by simp) (by simp only [LoopBound.steps]; grind)
  unfold request.same_values request.same_values_loop
  mvcgen [walk] <;> grind

@[spec] theorem values_agree_spec (m : request.Message) (a b : request.Field) :
    ⦃⌜Sound m ∧ Held m a ∧ Held m b⌝⦄ request.hoisted_values_agree m a b ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold request.hoisted_values_agree
  mvcgen <;> grind

@[spec] theorem conflict_spec (m : request.Message) (b : descriptor.Batch) (i : Std.Usize) :
    ⦃⌜Sound m ∧ b.items.val.length ≤ 67108864⌝⦄ request.hoisted_conflict m b i ⦃⇓ _ => ⌜True⌝⦄ := by
  refine total_iff.mpr fun ⟨sound, short⟩ => total (P := True) ?_ trivial
  have walk (row : Std.Usize) (under : Under m row) := loop_total
    (body := fun it => request.hoisted_conflict_loop.body m row it)
    (fun _ => True) (fun it => it.remaining.length) (fun _ => True)
    (by intro it _; unfold request.hoisted_conflict_loop.body; mvcgen <;> grind)
    ⟨b.hoisted.deref.val⟩ trivial (Nat.lt_succ_self _)
  unfold request.hoisted_conflict request.hoisted_conflict_loop
  mvcgen [walk] <;> grind

@[spec] theorem only_root_spec (ps : Slice domain.Pattern) :
    ⦃⌜True⌝⦄ descriptor.only_root ps ⦃⇓ _ => ⌜True⌝⦄ := by
  have walk := loop_total (body := fun it => descriptor.only_root_loop.body ps it)
    (fun _ => True) (fun it => it.remaining.length) (fun _ => True)
    (by intro it _; unfold descriptor.only_root_loop.body; mvcgen <;> grind)
    ⟨ps.val⟩ trivial (Nat.lt_succ_self _)
  unfold descriptor.only_root descriptor.only_root_loop
  mvcgen [walk]

@[spec] theorem partial_spec (d : descriptor.Method) (m : request.Message) :
    ⦃⌜Sound m⌝⦄ request.batch_partial d m ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold request.batch_partial
  mvcgen <;> grind

@[spec] theorem chosen_id_spec (m : request.Message) (b : descriptor.Batch) (i : Std.Usize) :
    ⦃⌜Sound m ∧ b.items.val.length ≤ 67108864 ∧ ∀ i, b.item_id = some i → i.val.length ≤ 67108864⌝⦄
    request.chosen_id m b i ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold request.chosen_id
  mvcgen <;> grind

@[spec] theorem unbound_spec (a : request.Address) :
    ⦃⌜True⌝⦄ request.Address.is_unbound a ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold request.Address.is_unbound
  mvcgen

@[spec] theorem direct_parent_spec (d : descriptor.Method) (n : name.Name) :
    ⦃⌜True⌝⦄ request.direct_parent d n ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold request.direct_parent descriptor.Method.is_standard descriptor.Standard.Insts.CoreCmpPartialEqStandard.eq
  mvcgen

@[spec] theorem holds_spec (a : request.Address) (n : name.Name) :
    ⦃⌜True⌝⦄ request.holds_item a n ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold request.holds_item
  mvcgen

@[spec] theorem outside_spec (d : descriptor.Method) (a : request.Address) (it : request.Item) :
    ⦃⌜True⌝⦄ request.outside_parent d a it ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold request.outside_parent
  mvcgen

@[spec] theorem same_resource_spec (m : request.Message) (d : descriptor.Method) (b : descriptor.Batch)
    (items : Slice request.Item) (l r : Std.Usize) :
    ⦃⌜Sound m ∧ b.items.val.length ≤ 67108864 ∧ (∀ i, b.item_id = some i → i.val.length ≤ 67108864) ∧
      l.val < items.val.length ∧ r.val < items.val.length⌝⦄
    request.same_resource m d b items l r ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold request.same_resource descriptor.Method.is_standard descriptor.Standard.Insts.CoreCmpPartialEqStandard.eq
  mvcgen <;> grind

@[spec] theorem duplicate_spec (m : request.Message) (d : descriptor.Method) (b : descriptor.Batch)
    (items : Slice request.Item) (i : Std.Usize) :
    ⦃⌜Sound m ∧ b.items.val.length ≤ 67108864 ∧ (∀ i, b.item_id = some i → i.val.length ≤ 67108864) ∧
      i.val < items.val.length⌝⦄
    request.is_duplicate m d b items i ⦃⇓ _ => ⌜True⌝⦄ := by
  refine total_iff.mpr fun ⟨sound, short, ids, inside⟩ => total (P := True) ?_ trivial
  have len := items.bound
  have walk := loop_total (body := fun o => request.is_duplicate_loop.body m d b items i o)
    (fun o => o.val ≤ items.val.length) (fun o => items.val.length - o.val) (fun _ => True)
    (by intro o ho; unfold request.is_duplicate_loop.body; mvcgen <;> grind)
    ⟨0, by decide⟩ (by simp) (by simp only [LoopBound.steps]; grind)
  exact walk

@[spec] theorem invalid_spec (m : request.Message) (d : descriptor.Method) (p : Option request.Check)
    (items : Slice request.Item) (i : Std.Usize) :
    ⦃⌜Sound m ∧ (∀ b, d.batch = some b → b.items.val.length ≤ 67108864 ∧
      ∀ i, b.item_id = some i → i.val.length ≤ 67108864) ∧ i.val < items.val.length⌝⦄
    request.item_invalid m d p items i ⦃⇓ _ => ⌜True⌝⦄ := by
  unfold request.item_invalid
  mvcgen <;> grind

end AuthzProof.BindingParts
