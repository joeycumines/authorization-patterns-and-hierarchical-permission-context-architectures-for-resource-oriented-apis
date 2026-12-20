module
public import AuthzProof.ShapeReady

/-! The parts of a method that interpretation assembles: paths, permissions,
    bindings, writers and batches. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
set_option linter.deprecated.syntax false
namespace AuthzProof.MethodParts
open Triple RequestTree Follow DescriptorSize ShapeReady Alternation
open GuardsTotal (Grounded Declared size)
open BindingParts (Key Bound WriterReady BatchReady RequirementReady pathOf target_path_spec)

attribute [local spec high] extend_any split_any
theorem slice_any {α : Type} (s : Slice α) (i : Std.Usize) :
    ⦃⌜True⌝⦄ Slice.index_usize s i ⦃⇓? x => ⌜s.val[i.val]? = some x⌝⦄ :=
  partial_iff.mpr fun _ _ e => by
    obtain ⟨h, rfl⟩ := Slice.index_usize_eq_ok_iff.mp e
    exact List.getElem?_eq_getElem h

attribute [local spec high] slice_any string_spec strings_spec annotation_spec message_spec qualified_spec join_spec named_spec
attribute [local spec 1] whatever

theorem literal (l a b) : (Str.ofBytes l a b).bytes.val.length = l.length := by simp [Str.ofBytes]
theorem slice_length {α : Type} {n : Std.Usize} (a : Array α n) : (Array.to_slice a).val.length = n.val := by
  simpa [Array.to_slice] using a.len

grind_pattern literal => Str.ofBytes l a b
attribute [local grind =] slice_length
attribute [local grind →] List.mem_of_getElem?

/-! ## Paths -/

theorem item_path_spec (t : name.Text) : ⦃⌜True⌝⦄ descriptor.register.item_path t
    ⦃⇓? r => ⌜r.val.length ≤ t.val.length + 2⌝⦄ := by
  unfold descriptor.register.item_path
  returned <;> grind

theorem item_parent_path_spec (t : name.Text) : ⦃⌜True⌝⦄ descriptor.register.item_parent_path t
    ⦃⇓? r => ⌜r.val.length ≤ t.val.length + 9⌝⦄ := by
  unfold descriptor.register.item_parent_path
  returned <;> grind

theorem item_request_path_spec (t n : name.Text) : ⦃⌜True⌝⦄ descriptor.register.item_request_path t n
    ⦃⇓? r => ⌜r.val.length ≤ t.val.length + 3 + n.val.length⌝⦄ := by
  unfold descriptor.register.item_request_path
  returned <;> grind

theorem id_field_name_spec (t : name.Text) : ⦃⌜True⌝⦄ descriptor.register.id_field_name t
    ⦃⇓? r => ⌜r.val.length ≤ 2 * t.val.length + 3⌝⦄ := by
  have walk := loop_partial
    (body := fun (x : core.slice.iter.Iter Std.U8 × alloc.vec.Vec Std.U8) =>
      descriptor.register.id_field_name_loop.body x.1 x.2)
    (fun x => x.2.val.length + 2 * x.1.remaining.length ≤ 2 * t.val.length)
    (fun o => o.val.length ≤ 2 * t.val.length)
    (by
      rintro ⟨iter, b⟩ fit
      dsimp only at fit ⊢
      unfold descriptor.register.id_field_name_loop.body
      returned <;> grind)
  unfold descriptor.register.id_field_name descriptor.register.id_field_name_loop
  returned [walk] <;> grind

theorem container_spec (t : name.Text) : ⦃⌜True⌝⦄ descriptor.register.repeated_path_container t
    ⦃⇓? r => ⌜∀ c, r = some c → c.val.length ≤ t.val.length⌝⦄ := by
  have walk := loop_partial (body := fun i => descriptor.register.repeated_path_container_loop.body t i)
    (fun _ => True) (fun r => ∀ c, r = some c → c.val.length ≤ t.val.length)
    (by
      intro i _
      unfold descriptor.register.repeated_path_container_loop.body
      returned <;> grind)
  unfold descriptor.register.repeated_path_container descriptor.register.repeated_path_container_loop
  returned [walk] <;> grind

attribute [local spec] item_path_spec item_parent_path_spec item_request_path_spec id_field_name_spec container_spec
  target_path_spec

theorem binding_container_spec (b : descriptor.Binding) (bound : Bound b) :
    ⦃⌜True⌝⦄ descriptor.register.binding_container b ⦃⇓? r => ⌜r.val.length ≤ 67108864⌝⦄ := by
  unfold descriptor.register.binding_container
  returned <;> grind [Bound]

theorem push_unique_spec (v : alloc.vec.Vec name.Text) (t) : ⦃⌜True⌝⦄ descriptor.register.push_unique_text v t
    ⦃⇓? r => ⌜∀ x ∈ r.2.val, x ∈ v.val ∨ x = t⌝⦄ := by
  unfold descriptor.register.push_unique_text
  returned <;> grind

attribute [local spec] binding_container_spec push_unique_spec

theorem item_containers_spec (m : descriptor.Method) (rs : ∀ r ∈ m.requirements.val, Bound r.binding)
    (a : ∀ a, m.address = some a → Bound a.binding) :
    ⦃⌜True⌝⦄ descriptor.register.item_containers m
    ⦃⇓? ts => ⌜∀ t ∈ ts.val, t.val.length ≤ 67108864⌝⦄ := by
  have walk := loop_partial
    (body := fun (x : core.slice.iter.Iter descriptor.Requirement × alloc.vec.Vec name.Text) =>
      descriptor.register.item_containers_loop.body x.1 x.2)
    (fun x => (∀ r ∈ x.1.remaining, Bound r.binding) ∧ ∀ t ∈ x.2.val, t.val.length ≤ 67108864)
    (fun ts => ∀ t ∈ ts.val, t.val.length ≤ 67108864)
    (by
      rintro ⟨iter, b⟩ ⟨rs, ok⟩
      dsimp only at rs ok ⊢
      unfold descriptor.register.item_containers_loop.body
      returned <;> grind)
  unfold descriptor.register.item_containers descriptor.register.item_containers_loop
  returned [walk] <;> grind

/-! ## Fields -/

theorem message_field_spec (m t) : ⦃⌜True⌝⦄ descriptor.register.Message.message_field m t
    ⦃⇓? r => ⌜∀ c, r = .Ok c → c ∈ m.fields.val⌝⦄ := by
  have walk := loop_partial (body := fun i => descriptor.register.Message.message_field_loop.body m t i)
    (fun _ => True) (fun r => ∀ c, r = .Ok c → c ∈ m.fields.val)
    (by
      intro i _
      unfold descriptor.register.Message.message_field_loop.body
      returned <;> grind)
  unfold descriptor.register.Message.message_field descriptor.register.Message.message_field_loop
  returned [walk]

theorem repeated_name_spec (m) : ⦃⌜True⌝⦄ descriptor.register.repeated_message_name m
    ⦃⇓? r => ⌜∀ t, r = some t → ∃ c ∈ m.fields.val, t = c.name⌝⦄ := by
  have walk := loop_partial (body := fun i => descriptor.register.repeated_message_name_loop.body i)
    (fun i => ∀ c ∈ i.remaining, c ∈ m.fields.val) (fun r => ∀ t, r = some t → ∃ c ∈ m.fields.val, t = c.name)
    (by
      intro i ok
      unfold descriptor.register.repeated_message_name_loop.body
      returned <;> grind)
  unfold descriptor.register.repeated_message_name descriptor.register.repeated_message_name_loop
  returned [walk] <;> grind

attribute [local spec] message_field_spec repeated_name_spec

theorem request_message_spec (s m) : ⦃⌜True⌝⦄ descriptor.register.Schema.request_message s m
    ⦃⇓? r => ⌜∀ x, r = .Ok x → x ∈ s.messages.val⌝⦄ := by
  unfold descriptor.register.Schema.request_message
  returned <;> grind

attribute [local spec] request_message_spec

theorem body_name_spec (s m r) (neat : Neat m) (fair : Fair r) :
    ⦃⌜True⌝⦄ descriptor.register.Schema.body_name s m r
    ⦃⇓? o => ⌜∀ t, o = .Ok t → t.val.length ≤ 33554433⌝⦄ := by
  unfold descriptor.register.Schema.body_name
  returned <;> grind [Neat, Tidy, Fair, Short]

attribute [local spec] body_name_spec

/-! ## Resources in use -/

theorem find_spec (rs : Slice descriptor.Resource) (n) : ⦃⌜True⌝⦄ descriptor.register.find_resource rs n
    ⦃⇓? r => ⌜∀ x, r = some x → x ∈ rs.val⌝⦄ := by
  have walk := loop_partial (body := fun i => descriptor.register.find_resource_loop.body n i)
    (fun i => ∀ c ∈ i.remaining, c ∈ rs.val) (fun r => ∀ x, r = some x → x ∈ rs.val)
    (by
      intro i ok
      unfold descriptor.register.find_resource_loop.body
      returned <;> grind)
  unfold descriptor.register.find_resource descriptor.register.find_resource_loop
  returned [walk] <;> grind

theorem patterns_clone_spec (v : alloc.vec.Vec domain.Pattern) {Q : PostCond _ Triple.Shape} :
    ⦃Q.1 v⦄ alloc.vec.CloneVec.clone domain.Pattern.Insts.CoreCloneClone v ⦃Q⦄ := by
  rw [patterns_same]; exact fun h => h

attribute [local spec high] patterns_clone_spec

theorem pattern_parent_spec (p : domain.Pattern) : ⦃⌜True⌝⦄ descriptor.geometry.Pattern.parent p
    ⦃⇓? q => ⌜Alternates p.atoms.val → Alternates q.atoms.val⌝⦄ :=
  partial_iff.mpr fun _ _ e h => by rw [pattern_parent] at e; cases e; exact h.take _

attribute [local spec high] pattern_parent_spec

/-- Deriving parents keeps the shape of declared patterns. -/
theorem parents_spec (r : descriptor.Resource) :
    ⦃⌜True⌝⦄ descriptor.geometry.Resource.parents r ⦃⇓? v => ⌜Regular r.patterns.val → Regular v.val⌝⦄ := by
  refine partial_iff.mpr fun _ v e regular => of_ok (Q := fun v => Regular v.val) ?_ trivial e
  have walk := loop_partial
    (body := fun (x : core.slice.iter.Iter domain.Pattern × alloc.vec.Vec domain.Pattern) =>
      descriptor.geometry.Resource.parents_loop.body x.1 x.2)
    (fun x => Regular x.1.remaining ∧ Regular x.2.val) (fun v => Regular v.val)
    (by
      rintro ⟨iter, out⟩ ⟨rest, ok⟩
      dsimp only at rest ok ⊢
      unfold descriptor.geometry.Resource.parents_loop.body
      returned <;> grind [Regular])
  unfold descriptor.geometry.Resource.parents descriptor.geometry.Resource.parents_loop
  returned [walk] <;> grind [Regular]

theorem parent_patterns_spec (v : alloc.vec.Vec domain.Pattern) :
    ⦃⌜True⌝⦄ descriptor.register.parent_patterns v ⦃⇓? w => ⌜Regular v.val → Regular w.val⌝⦄ := by
  refine partial_iff.mpr fun _ w e regular => of_ok (Q := fun w => Regular w.val) ?_ trivial e
  have walk := loop_partial
    (body := fun (x : core.slice.iter.Iter domain.Pattern × alloc.vec.Vec domain.Pattern) =>
      descriptor.register.parent_patterns_loop0.body x.1 x.2)
    (fun x => Regular x.1.remaining ∧ Regular x.2.val) (fun v => Regular v.val)
    (by
      rintro ⟨iter, out⟩ ⟨rest, ok⟩
      dsimp only at rest ok ⊢
      unfold descriptor.register.parent_patterns_loop0.body
      returned <;> grind [Regular])
  unfold descriptor.register.parent_patterns descriptor.register.parent_patterns_loop0
  returned [walk] <;> grind [Regular]

attribute [local spec] parents_spec

theorem resource_clone_spec (r : descriptor.Resource) (fair : Fair r) :
    ⦃⌜True⌝⦄ descriptor.Resource.Insts.CoreCloneClone.clone r ⦃⇓? x => ⌜Fair x⌝⦄ := by
  have make := @Fair.mk
  unfold descriptor.Resource.Insts.CoreCloneClone.clone
  returned <;> grind [Fair]

theorem standard_permission_spec (r o) (fair : Fair r) :
    ⦃⌜True⌝⦄ descriptor.register.standard_permission r o ⦃⇓? p => ⌜Key p⌝⦄ := by
  unfold descriptor.register.standard_permission
  returned <;> grind [Key, Fair, Short]

theorem target_clone_spec (t : descriptor.Target) {Q : PostCond _ Triple.Shape} :
    ⦃Q.1 t⦄ descriptor.Target.Insts.CoreCloneClone.clone t ⦃Q⦄ := by
  cases t <;> simp only [descriptor.Target.Insts.CoreCloneClone.clone, textClone] <;> exact fun h => h

attribute [local spec] find_spec standard_permission_spec target_clone_spec

theorem binding_clone_spec (b : descriptor.Binding) :
    ⦃⌜True⌝⦄ descriptor.Binding.Insts.CoreCloneClone.clone b ⦃⇓? x => ⌜x.target = b.target ∧ x.patterns = b.patterns⌝⦄ := by
  unfold descriptor.Binding.Insts.CoreCloneClone.clone
  returned

attribute [local spec] binding_clone_spec

theorem chosen_id_spec (m c) (rs : Slice descriptor.Resource) (fair : ∀ r ∈ rs.val, Fair r) :
    ⦃⌜True⌝⦄ descriptor.register.chosen_id_field m c rs
    ⦃⇓? r => ⌜∀ t, r = some t → t.val.length ≤ 67108864⌝⦄ := by
  unfold descriptor.register.chosen_id_field
  returned <;> grind [Fair, Short]

theorem create_target_spec (r) (t : name.Text) (short : Short t) :
    ⦃⌜True⌝⦄ descriptor.register.batch_create_target r t
    ⦃⇓? x => ⌜∀ p, pathOf x = some p → p.val.length ≤ 67108864⌝⦄ := by
  unfold descriptor.register.batch_create_target
  returned <;> grind [pathOf, Short]

theorem names_or_requests_spec (s m r) : ⦃⌜True⌝⦄ descriptor.register.batch_names_or_requests s m r
    ⦃⇓? o => ⌜∀ t, o = .Ok t → t.val.length ≤ 8⌝⦄ := by
  unfold descriptor.register.batch_names_or_requests
  returned <;> grind

theorem shape_parent_spec (s m r ps) : ⦃⌜True⌝⦄ descriptor.register.Schema.shape_parent s m r ps
    ⦃⇓? o => ⌜∀ x, o = .Ok x → ∀ p, pathOf x = some p → p.val.length ≤ 67108864⌝⦄ := by
  unfold descriptor.register.Schema.shape_parent
  returned <;> grind [pathOf]

attribute [local spec] chosen_id_spec create_target_spec names_or_requests_spec shape_parent_spec

theorem address_spec (s m r o) (neat : Neat m) (modest : Modest s) (fair : Fair r) :
    ⦃⌜True⌝⦄ descriptor.register.Schema.shape_address s m r o
    ⦃⇓? o => ⌜∀ a, o = .Ok a → Bound a.binding ∧ Regular a.binding.patterns.val⌝⦄ := by
  have all := modest.messages
  have regular := fair.patterns
  unfold descriptor.register.Schema.shape_address
  returned <;> grind [Bound, pathOf, Short]

attribute [local spec] address_spec

/-! ## Writers -/

/-- A writer that is ready, with a shape that a descriptor could hold. -/
structure Writes (w : guards.Writer) : Prop where
  ready : WriterReady w
  small : size w.shape.messages.val ≤ 16777216

variable {bytes : Slice Std.U8} {s : descriptor.schema.Schema}

theorem shape_spec (decoded : descriptor.schema.Schema.decode bytes = .ok (.Ok s)) (r) (fair : Fair r) :
    ⦃⌜True⌝⦄ descriptor.field_guards.shape s r
    ⦃⇓? o => ⌜∀ h, o = .Ok h → Grounded h.messages.val ∧
      (∀ ms ∈ h.messages.val, ∀ x ∈ ms.val, x.name.val.length ≤ 67108864) ∧
      (∀ g, Declared h.messages.val g → Key g) ∧ size h.messages.val ≤ 16777216⌝⦄ :=
  partial_iff.mpr fun _ _ e _h same => shape_fact decoded fair (same ▸ e)

set_option maxHeartbeats 2000000 in
theorem writer_spec (decoded : descriptor.schema.Schema.decode bytes = .ok (.Ok s)) (m r) (a : descriptor.Address)
    (neat : Neat m) (modest : Modest s) (fair : Fair r) (bound : Bound a.binding)
    (regular : Regular a.binding.patterns.val) :
    ⦃⌜True⌝⦄ descriptor.register.Schema.shape_writer s m r a
    ⦃⇓? o => ⌜∀ w, o = .Ok (some w) → Writes w⌝⦄ := by
  have all := modest.messages
  have make := @Writes.mk
  have ready := @WriterReady.mk
  have shape := shape_spec decoded r fair
  have keep : ∀ b : descriptor.Binding, b.target = a.binding.target → Bound b := by
    intro b e; unfold Bound; rw [e]; exact bound
  unfold descriptor.register.Schema.shape_writer
  returned [shape] <;> grind [Neat, Tidy, Short, BindingReads.Named]

/-! ## Requirements -/

theorem upsert_spec (m r) (a : descriptor.Address) (fair : Fair r) (bound : Bound a.binding) :
    ⦃⌜True⌝⦄ descriptor.register.Schema.standard_upsert s m r a
    ⦃⇓? o => ⌜∀ q, o = .Ok (some q) → RequirementReady q⌝⦄ := by
  have make := @RequirementReady.mk
  have regular := fair.patterns
  unfold descriptor.register.Schema.standard_upsert
  returned <;> grind (gen := 40) [Bound, pathOf]

attribute [local spec] upsert_spec item_containers_spec

/-! ## Batches -/

theorem batch_parent_spec (m i) (rs : Slice descriptor.Resource) (v) (fair : ∀ r ∈ rs.val, Fair r) : ⦃⌜True⌝⦄ descriptor.register.Schema.batch_parent s m i rs v
    ⦃⇓? o => ⌜∀ b, o = .Ok (some b) → Bound b ∧ Regular b.patterns.val⌝⦄ := by
  have regular := fun r h => (fair r h).patterns
  unfold descriptor.register.Schema.batch_parent
  returned <;> grind [Bound, pathOf]

attribute [local spec] batch_parent_spec

theorem batch_spec (v r) (m : descriptor.Method) (i o) (rs : Slice descriptor.Resource) (d ws) (neat : Neat i)
    (fair : ∀ r ∈ rs.val, Fair r) (reqs : ∀ r ∈ m.requirements.val, Bound r.binding)
    (a : ∀ a, m.address = some a → Bound a.binding) :
    ⦃⌜True⌝⦄ descriptor.register.Schema.read_batch s v r m i o rs d ws
    ⦃⇓? o => ⌜∀ b, o = .Ok (some b) → BatchReady b⌝⦄ := by
  have make := @BatchReady.mk
  unfold descriptor.register.Schema.read_batch
  returned <;> grind [Neat, Tidy, Short]
end AuthzProof.MethodParts
