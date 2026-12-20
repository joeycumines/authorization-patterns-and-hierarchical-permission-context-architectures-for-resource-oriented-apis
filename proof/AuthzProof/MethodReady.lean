module
public import AuthzProof.MethodParts

/-! Every method interpretation assembles is ready for binding. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
set_option linter.deprecated.syntax false
namespace AuthzProof.MethodReady
open Triple RequestTree Follow DescriptorSize ShapeReady MethodParts Alternation
open GuardsTotal (Grounded Declared size)
open BindingParts (Key Bound WriterReady BatchReady RequirementReady Ready pathOf target_path_spec)

attribute [local spec high] extend_any split_any slice_any string_spec strings_spec annotation_spec
  messages_spec option_spec merged_spec message_spec service_spec qualified_spec join_spec named_spec
attribute [local spec] find_spec message_field_spec address_spec upsert_spec
attribute [local spec 1] whatever
grind_pattern literal => Str.ofBytes l a b
attribute [local grind =] slice_length
attribute [local grind →] List.mem_of_getElem?

variable {bytes : Slice Std.U8} {s : descriptor.schema.Schema}

/-! ## Requirements -/

theorem plural_spec (rs : Slice descriptor.Resource) (n) (fair : ∀ r ∈ rs.val, Fair r) :
    ⦃⌜True⌝⦄ descriptor.register.plural_for rs n ⦃⇓? o => ⌜∀ t, o = .Ok t → Short t⌝⦄ := by
  unfold descriptor.register.plural_for
  returned <;> grind [Fair]

attribute [local spec] plural_spec

theorem requirement_plural_spec (rs : Slice descriptor.Resource) (n a) (fair : ∀ r ∈ rs.val, Fair r) :
    ⦃⌜True⌝⦄ descriptor.register.plural_for_requirement rs n a ⦃⇓? o => ⌜∀ t, o = .Ok t → Short t⌝⦄ := by
  have service : ∀ a b, Short (Str.ofBytes [115, 101, 114, 118, 105, 99, 101] a b).bytes := by
    intro a b; simp [Short, literal, limit]
  unfold descriptor.register.plural_for_requirement
  returned <;> grind

theorem condition_spec (m) (r : descriptor.record.Record) (small : Small r) :
    ⦃⌜True⌝⦄ descriptor.register.read_requirement_condition s m r
    ⦃⇓? o => ⌜∀ t, o = .Ok (some t) → Short t⌝⦄ := by
  unfold descriptor.register.read_requirement_condition
  returned <;> grind

theorem resource_for_spec (rs : Slice descriptor.Resource) (n) : ⦃⌜True⌝⦄ descriptor.register.resource_for_message rs n
    ⦃⇓? r => ⌜∀ x, r = some x → x ∈ rs.val⌝⦄ := by
  have walk := loop_partial (body := fun i => descriptor.register.resource_for_message_loop.body n i)
    (fun i => ∀ c ∈ i.remaining, c ∈ rs.val) (fun r => ∀ x, r = some x → x ∈ rs.val)
    (by
      intro i ok
      unfold descriptor.register.resource_for_message_loop.body
      returned <;> grind)
  unfold descriptor.register.resource_for_message descriptor.register.resource_for_message_loop
  returned [walk] <;> grind

attribute [local spec] requirement_plural_spec condition_spec resource_for_spec

theorem default_target_spec (m t) (rs : Slice descriptor.Resource) (neat : Neat m) (fair : ∀ r ∈ rs.val, Fair r) :
    ⦃⌜True⌝⦄ descriptor.register.Schema.default_target s m t rs
    ⦃⇓? o => ⌜∀ x, o = .Ok x → x.2.val.length ≤ 67108864⌝⦄ := by
  have walk := loop_partial
    (body := fun i => descriptor.register.Schema.default_target_loop.body s m t rs i)
    (fun _ => True) (fun o => ∀ x, o = .Ok x → x.2.val.length ≤ 67108864)
    (by
      intro i _
      unfold descriptor.register.Schema.default_target_loop.body
      returned <;> grind [Neat, Tidy, Fair, Short])
  unfold descriptor.register.Schema.default_target descriptor.register.Schema.default_target_loop
  returned [walk] <;> grind

attribute [local spec] default_target_spec

theorem requirement_target_spec (m r) (f : name.Text) (t p) (rs : Slice descriptor.Resource) (a) (neat : Neat m)
    (fair : ∀ r ∈ rs.val, Fair r) (short : Short f) :
    ⦃⌜True⌝⦄ descriptor.register.Schema.resolve_requirement_target s m r f t p rs a
    ⦃⇓? o => ⌜∀ x, o = .Ok x → x.2.1.val.length ≤ 67108864⌝⦄ := by
  unfold descriptor.register.Schema.resolve_requirement_target
  returned <;> grind [Short]

theorem target_kind_spec (m) (p : name.Text) (b) (short : p.val.length ≤ 67108864) :
    ⦃⌜True⌝⦄ descriptor.register.Schema.resolve_requirement_target_kind s m p b
    ⦃⇓? o => ⌜∀ x, o = .Ok x → ∀ p, pathOf x = some p → p.val.length ≤ 67108864⌝⦄ := by
  unfold descriptor.register.Schema.resolve_requirement_target_kind
  returned <;> grind [pathOf]

attribute [local spec high] patterns_clone_spec

theorem plural_patterns_spec (rs : Slice descriptor.Resource) (n) (fair : ∀ r ∈ rs.val, Fair r) :
    ⦃⌜True⌝⦄ descriptor.register.plural_patterns rs n ⦃⇓? o => ⌜∀ v, o = .Ok v → Regular v.val⌝⦄ := by
  have regular := fun r h => (fair r h).patterns
  unfold descriptor.register.plural_patterns
  returned <;> grind

theorem requirement_patterns_spec (m) (rs : Slice descriptor.Resource) (n p b) (fair : ∀ r ∈ rs.val, Fair r) :
    ⦃⌜True⌝⦄ descriptor.register.Schema.resolve_requirement_patterns s m rs n p b
    ⦃⇓? o => ⌜∀ v, o = .Ok v → Regular v.val⌝⦄ := by
  have plural := fun n => plural_patterns_spec rs n fair
  have root := Alternates.nil
  unfold descriptor.register.Schema.resolve_requirement_patterns descriptor.register.root_only_patterns
  returned [plural, parent_patterns_spec] <;> grind [Regular]

attribute [local spec] requirement_target_spec target_kind_spec requirement_patterns_spec

set_option maxHeartbeats 4000000 in
theorem requirement_spec (m) (o : descriptor.record.Record) (rs : Slice descriptor.Resource) (a) (small : Small o)
    (neat : Neat m) (fair : ∀ r ∈ rs.val, Fair r) :
    ⦃⌜True⌝⦄ descriptor.register.Schema.read_requirement s m o rs a
    ⦃⇓? o => ⌜∀ x, o = .Ok x → RequirementReady x⌝⦄ := by
  have make := @RequirementReady.mk
  unfold descriptor.register.Schema.read_requirement
  returned <;> grind [Bound, Key, Short]

attribute [local spec] requirement_spec

theorem requirements_spec (m) (os : Slice descriptor.record.Record) (rs : Slice descriptor.Resource) (a)
    (small : ∀ o ∈ os.val, Small o) (neat : Neat m) (fair : ∀ r ∈ rs.val, Fair r) :
    ⦃⌜True⌝⦄ descriptor.register.Schema.read_requirements_list s m os rs a
    ⦃⇓? o => ⌜∀ x, o = .Ok x → (∀ r ∈ x.val, RequirementReady r) ∧ x.val.length ≤ os.val.length⌝⦄ := by
  have walk := loop_partial
    (body := fun (x : core.slice.iter.Iter descriptor.record.Record × alloc.vec.Vec descriptor.Requirement) =>
      descriptor.register.Schema.read_requirements_list_loop.body s m rs a x.1 x.2)
    (fun x => (∀ o ∈ x.1.remaining, Small o) ∧ (∀ r ∈ x.2.val, RequirementReady r) ∧
      x.2.val.length + x.1.remaining.length ≤ os.val.length)
    (fun o => ∀ x, o = .Ok x → (∀ r ∈ x.val, RequirementReady r) ∧ x.val.length ≤ os.val.length)
    (by
      rintro ⟨iter, out⟩ ⟨small, ok, len⟩
      dsimp only at small ok len ⊢
      unfold descriptor.register.Schema.read_requirements_list_loop.body
      returned <;> grind)
  unfold descriptor.register.Schema.read_requirements_list descriptor.register.Schema.read_requirements_list_loop
  returned [walk] <;> grind

attribute [local spec] requirements_spec

/-! ## Methods -/

/-- A method whose parts are ready, with no more requirements than a descriptor could hold. -/
structure Made (m : descriptor.Method) : Prop where
  requirements : ∀ r ∈ m.requirements.val, RequirementReady r
  address : ∀ a, m.address = some a → Bound a.binding
  writer : ∀ w, m.writer = some w → Writes w
  few : m.requirements.val.length ≤ 16777216
  regular : ∀ a, m.address = some a → Regular a.binding.patterns.val

theorem Made.ready {m : descriptor.Method} (h : Made m) (b : ∀ b, m.batch = some b → BatchReady b) : Ready m := by
  refine ⟨h.requirements, b, h.address, fun w e => (h.writer w e).ready, ?_, h.regular⟩
  have big : 6 * 16777216 + 2 < UScalarTy.Usize.size := by decide
  have few := h.few
  cases e : m.writer with
  | none => simp only [Option.elim]; omega
  | some w => have := (h.writer w e).small; simp only [Option.elim]; omega

theorem residual_spec (p r d e) : ⦃⌜True⌝⦄ descriptor.register.Method.residual p r d e
    ⦃⇓? m => ⌜m.requirements.val = [] ∧ m.address = none ∧ m.writer = none ∧ m.batch = none⌝⦄ := by
  unfold descriptor.register.Method.residual
  returned <;> grind

theorem Made.residual {m : descriptor.Method} (h : m.requirements.val = [] ∧ m.address = none ∧ m.writer = none ∧
    m.batch = none) : Made m ∧ Ready m := by
  obtain ⟨r, a, w, b⟩ := h
  have made : Made m := ⟨by simp [r], by simp [a], by simp [w], by simp [r], by simp [a]⟩
  exact ⟨made, made.ready (by simp [b])⟩

theorem Made.fill {m : descriptor.Method} (h : m.requirements.val = [] ∧ m.address = none ∧ m.writer = none ∧
    m.batch = none) {q : alloc.vec.Vec descriptor.Requirement} {f} (ready : ∀ r ∈ q.val, RequirementReady r)
    (few : q.val.length ≤ 16777216) : Made { m with requirements := q, item_filter := f } :=
  ⟨ready, by simp [h.2.1], by simp [h.2.2.1], few, by simp [h.2.1]⟩

theorem Made.finish {m : descriptor.Method} (h : Made m) {b e} (k : ∀ x, b = some x → BatchReady x) :
    Ready { m with effect := e, batch := b } :=
  ready (m := { m with effect := e, batch := b }) ⟨h.requirements, h.address, h.writer, h.few, h.regular⟩ k

section
variable (decoded : descriptor.schema.Schema.decode bytes = .ok (.Ok s)) (modest : Modest s)
include decoded modest

set_option maxHeartbeats 1000000 in
theorem attach_spec (v r) (m : descriptor.Method) (i o) (rs : Slice descriptor.Resource) (neat : Neat i)
    (fair : ∀ r ∈ rs.val, Fair r) (made : Made m) :
    ⦃⌜True⌝⦄ descriptor.register.Schema.attach_shape s v r m i o rs
    ⦃⇓? o => ⌜Made o.2 ∧ o.2.batch = m.batch⌝⦄ := by
  have make := @Made.mk
  have made' := made
  obtain ⟨f1, f2, f3, f4, f5⟩ := made'
  have writer := fun r (a : descriptor.Address) (f : Fair r) (b : Bound a.binding)
      (g : Regular a.binding.patterns.val) => writer_spec decoded i r a neat modest f b g
  unfold descriptor.register.Schema.attach_shape
  returned [writer] <;> grind [Bound]

set_option maxHeartbeats 1000000 in
theorem declared_spec (v r p) (o : descriptor.record.Record) (b) (rs : Slice descriptor.Resource) (a)
    (parsed : Parsed o) (fair : ∀ r ∈ rs.val, Fair r) :
    ⦃⌜True⌝⦄ descriptor.register.Schema.read_declared s v r p o b rs a
    ⦃⇓? o => ⌜∀ m, o = .Ok m → Ready m⌝⦄ := by
  have all := modest.messages
  have attach := fun m i o (n : Neat i) (k : Made m) => attach_spec decoded modest v r m i o rs n fair k
  have batch := fun (m : descriptor.Method) i o d ws (n : Neat i) (k : Made m) =>
    batch_spec (s := s) v r m i o rs d ws n fair (fun q h => (k.requirements q h).binding) k.address
  unfold descriptor.register.Schema.read_declared
  returned [attach, batch, residual_spec] <;> grind [Parsed, Made.fill, Made.finish]

end
/-! ## Standard methods -/

attribute [local spec] permission_spec binding_clone_spec residual_spec

theorem Made.build {m : descriptor.Method} {q : alloc.vec.Vec descriptor.Requirement} {a : descriptor.Address}
    {w : Option guards.Writer} (ready : ∀ r ∈ q.val, RequirementReady r) (few : q.val.length ≤ 2)
    (bound : Bound a.binding ∧ Regular a.binding.patterns.val) (writer : ∀ x, w = some x → Writes x) :
    Made { m with requirements := q, address := some a, writer := w } :=
  ⟨ready, by rintro _ ⟨⟩; exact bound.1, writer, Nat.le_trans few (by decide), by rintro _ ⟨⟩; exact bound.2⟩

theorem Made.built {m : descriptor.Method} {q : alloc.vec.Vec descriptor.Requirement} {a : descriptor.Address}
    {w : Option guards.Writer} {b} (ready : ∀ r ∈ q.val, RequirementReady r) (few : q.val.length ≤ 2)
    (bound : Bound a.binding ∧ Regular a.binding.patterns.val) (writer : ∀ x, w = some x → Writes x) (batch : ∀ x, b = some x → BatchReady x) :
    Ready { m with requirements := q, address := some a, batch := b, writer := w } :=
  Made.ready (m := { m with requirements := q, address := some a, batch := b, writer := w })
    ⟨ready, by rintro _ ⟨⟩; exact bound.1, writer, Nat.le_trans few (by decide), by rintro _ ⟨⟩; exact bound.2⟩ batch

/-- What a requirement takes from the address it is made at. -/
abbrev Sited (b : descriptor.Binding) : Prop := Bound b ∧ Regular b.patterns.val

theorem Rebind {b : descriptor.Binding} {v} (h : Sited b) : Sited { b with wildcard_variables := v } := h

section
variable (decoded : descriptor.schema.Schema.decode bytes = .ok (.Ok s)) (modest : Modest s)
include decoded modest

omit modest in
theorem shape_writer_fact {i r a w} (modest : Modest s) (e : descriptor.register.Schema.shape_writer s i r a = .ok (.Ok w))
    (n : Neat i) (f : Fair r) (b : Sited a.binding) : ∀ x, w = some x → Writes x := by
  rintro x rfl; exact of_ok (writer_spec decoded i r a n modest f b.1 b.2) trivial e x rfl

end

theorem read_batch_fact {v r m i o} {rs : Slice descriptor.Resource} {d ws b}
    (e : descriptor.register.Schema.read_batch s v r m i o rs d ws = .ok (.Ok b))
    (n : Neat i) (fair : ∀ r ∈ rs.val, Fair r) (k : Made m) : ∀ x, b = some x → BatchReady x := by
  rintro x rfl
  exact of_ok (batch_spec v r m i o rs d ws n fair (fun q h => (k.requirements q h).binding) k.address) trivial e x rfl

theorem standard_upsert_fact {i r a w} (e : descriptor.register.Schema.standard_upsert s i r a = .ok (.Ok w))
    (f : Fair r) (b : Bound a.binding) : ∀ x, w = some x → RequirementReady x := by
  rintro x rfl; exact of_ok (upsert_spec i r a f b) trivial e x rfl

theorem shape_address_fact {i r o a} (e : descriptor.register.Schema.shape_address s i r o = .ok (.Ok a))
    (n : Neat i) (modest : Modest s) (f : Fair r) : Sited a.binding := of_ok (address_spec s i r o n modest f) trivial e a rfl

theorem standard_permission_fact {r o p} (e : descriptor.register.standard_permission r o = .ok p)
    (f : Fair r) : Key p := of_ok (standard_permission_spec r o f) trivial e

theorem binding_clone_fact {b x : descriptor.Binding} (e : descriptor.Binding.Insts.CoreCloneClone.clone b = .ok x)
    (h : Sited b) : Sited x := by
  obtain ⟨t, p⟩ := of_ok (binding_clone_spec b) trivial e
  unfold Sited Bound; rw [t, p]; exact h

theorem residual_fact {p r d e m} (h : descriptor.register.Method.residual p r d e = .ok m) : m.requirements.val = [] :=
  (of_ok (residual_spec p r d e) trivial h).1

theorem message_fact {n m} (e : descriptor.schema.Schema.message s n = .ok (some m)) (modest : Modest s) : Neat m :=
  modest.messages m (of_ok (message_spec (s := s) n) trivial e m rfl)

theorem index_fact' {α : Type} {s : Slice α} {i x} (e : Slice.index_usize s i = .ok x) : x ∈ s.val :=
  List.mem_of_getElem? (of_ok (slice_any s i) trivial e)

theorem push_fact' {α : Type} {v w : alloc.vec.Vec α} {x} (e : alloc.vec.Vec.push v x = .ok w) : w.val = v.val ++ [x] :=
  of_ok (push_any v x) trivial e

theorem one {p : descriptor.Permission} {b} (k : Key p) (h : Sited b) :
    RequirementReady { permission := p, binding := b, condition := none } := ⟨h.1, k, by simp, h.2⟩

/-- The requirements of a standard method: its own, and at most one for a missing resource. -/
local instance : Carry (alloc.vec.Vec descriptor.Requirement) :=
  ⟨fun v => (∀ r ∈ v.val, RequirementReady r) ∧ v.val.length ≤ 2⟩

set_option maxHeartbeats 8000000 in
theorem standard_fact {v r p} {o : descriptor.record.Record} {rs : Slice descriptor.Resource} {x}
    (decoded : descriptor.schema.Schema.decode bytes = .ok (.Ok s)) (modest : Modest s)
    (h : descriptor.register.Schema.read_standard s v r p o rs = .ok x)
    (fair : ∀ r ∈ rs.val, Fair r) : ∀ m, x = .Ok m → Ready m := by
  rintro m rfl
  unfold descriptor.register.Schema.read_standard at h
  follow h
  all_goals first | exact trivial | (cases h; done) | skip
  all_goals simp only [Carry.holds] at *
  all_goals have writer := fun {i r a w} => shape_writer_fact (i := i) (r := r) (a := a) (w := w) decoded modest
  all_goals have message := fun {n m} (e : descriptor.schema.Schema.message s n = .ok (some m)) => message_fact e modest
  all_goals try cases h
  all_goals grind [→ branch_continue, → read_batch_fact, → standard_upsert_fact, → shape_address_fact,
    → standard_permission_fact, → binding_clone_fact, → residual_fact, → index_fact', → push_fact', one, Rebind,
    Made.build, Made.built]
end AuthzProof.MethodReady
