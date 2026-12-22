module
public import AuthzProof.SchemaExtent
public import AuthzProof.ResourceSize
public import AuthzProof.BindingParts

/-! The guard shape interpretation builds for a write: every member refers to a
    message the shape has, names are short, and there is room to list them. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
set_option linter.deprecated.syntax false
namespace AuthzProof.ShapeReady
open Triple RequestTree Follow DescriptorSize
open GuardsTotal (Grounded Declared size)
open BindingParts (Key)

attribute [local spec high] extend_any split_any
attribute [local spec] string_spec annotation_spec message_spec qualified_spec
attribute [local spec 1] whatever

theorem authz_spec (s f c) : ⦃⌜True⌝⦄ descriptor.field_guards.field_authz s f c
    ⦃⇓? r => ⌜∀ a, r = .Ok (some a) → Short a.operation⌝⦄ := by
  unfold descriptor.field_guards.field_authz
  returned <;> grind [Parsed]

theorem permission_spec (a) (r : descriptor.Resource) (short : Short a.operation) (fair : Fair r) :
    ⦃⌜True⌝⦄ descriptor.field_guards.permission_for a r ⦃⇓? r => ⌜∀ p, r = .Ok p → Key p⌝⦄ := by
  unfold descriptor.field_guards.permission_for
  returned <;> grind [Key, Short, Fair.plural]

theorem intern_spec (names : alloc.vec.Vec name.Text) (n) : ⦃⌜True⌝⦄ descriptor.field_guards.intern names n
    ⦃⇓? r => ⌜r.1.val < r.2.val.length ∧ names.val.length ≤ r.2.val.length⌝⦄ := by
  have walk := loop_partial (body := fun i => descriptor.field_guards.intern_loop.body names n i)
    (fun i => i.val ≤ names.val.length)
    (fun r => r.1.val < r.2.val.length ∧ names.val.length ≤ r.2.val.length)
    (by
      intro i ok
      unfold descriptor.field_guards.intern_loop.body
      returned <;> grind)
  unfold descriptor.field_guards.intern descriptor.field_guards.intern_loop
  returned [walk] <;> grind

attribute [local spec] authz_spec permission_spec intern_spec

/-- What a member keeps while the list of message types grows to `n`. -/
structure Sure (n : Nat) (x : guards.Member) : Prop where
  name : x.name.val.length ≤ 67108864
  child : ∀ c, x.child = some c → c.val < n
  key : ∀ g, x.guard = some g → Key g

theorem Sure.mono {n m x} (h : Sure n x) (le : n ≤ m) : Sure m x :=
  ⟨h.name, fun c e => Nat.lt_of_lt_of_le (h.child c e) le, h.key⟩

theorem member_spec (s) (r : descriptor.Resource) (m c) (names : alloc.vec.Vec name.Text) (fair : Fair r) (tidy : Tidy c) :
    ⦃⌜True⌝⦄ descriptor.field_guards.member s r m c names
    ⦃⇓? o => ⌜names.val.length ≤ o.2.val.length ∧ ∀ x, o.1 = .Ok x → Sure o.2.val.length x⌝⦄ := by
  have make := @Sure.mk
  have short := tidy.name
  unfold descriptor.field_guards.member
  returned <;> grind [Short]

attribute [local spec] member_spec

theorem members_spec (s) (r : descriptor.Resource) (m) (names : alloc.vec.Vec name.Text) (fair : Fair r) (neat : Neat m) :
    ⦃⌜True⌝⦄ descriptor.field_guards.members s r m names
    ⦃⇓? o => ⌜names.val.length ≤ o.2.val.length ∧ ∀ xs, o.1 = .Ok xs → ∀ x ∈ xs.val, Sure o.2.val.length x⌝⦄ := by
  have walk := loop_partial
    (body := fun (y : core.slice.iter.Iter descriptor.schema.Column × alloc.vec.Vec name.Text × alloc.vec.Vec guards.Member) =>
      descriptor.field_guards.members_loop.body s r m.file m.name m.fields m.map_entry m.options y.1 y.2.1 y.2.2)
    (fun y => (∀ c ∈ y.1.remaining, Tidy c) ∧ names.val.length ≤ y.2.1.val.length ∧
      ∀ x ∈ y.2.2.val, Sure y.2.1.val.length x)
    (fun o => names.val.length ≤ o.2.val.length ∧ ∀ xs, o.1 = .Ok xs → ∀ x ∈ xs.val, Sure o.2.val.length x)
    (by
      rintro ⟨iter, ns, xs⟩ ⟨tidy, le, sure⟩
      dsimp only at tidy le sure ⊢
      have mono := @Sure.mono
      unfold descriptor.field_guards.members_loop.body
      returned <;> grind)
  unfold descriptor.field_guards.members descriptor.field_guards.members_loop
  returned [walk] <;> grind [Neat]

attribute [local spec] members_spec

theorem walk_spec (s) (r : descriptor.Resource) (fair : Fair r) (modest : Modest s) :
    ⦃⌜True⌝⦄ descriptor.field_guards.shape s r
    ⦃⇓? o => ⌜∀ h, o = .Ok h → ∀ ms ∈ h.messages.val, ∀ x ∈ ms.val, Sure h.messages.val.length x⌝⦄ := by
  have walk : ∀ names : alloc.vec.Vec name.Text, ⦃⌜True⌝⦄ descriptor.field_guards.shape_loop s r.message
      r.service r.noun r.name_field r.resource_type r.plural r.patterns
      (alloc.vec.Vec.new (alloc.vec.Vec guards.Member)) names ⟨0, by decide⟩
      ⦃⇓? o => ⌜∀ h, o = .Ok h → ∀ ms ∈ h.messages.val, ∀ x ∈ ms.val, Sure h.messages.val.length x⌝⦄ :=
    fun names => loop_partial
    (body := fun (y : alloc.vec.Vec (alloc.vec.Vec guards.Member) × alloc.vec.Vec name.Text × Std.Usize) =>
      descriptor.field_guards.shape_loop.body s r.message r.service r.noun r.name_field r.resource_type
        r.plural r.patterns y.1 y.2.1 y.2.2)
    (fun y => y.1.val.length = y.2.2.val ∧ y.2.2.val ≤ y.2.1.val.length ∧
      ∀ ms ∈ y.1.val, ∀ x ∈ ms.val, Sure y.2.1.val.length x)
    (fun o => ∀ h, o = .Ok h → ∀ ms ∈ h.messages.val, ∀ x ∈ ms.val, Sure h.messages.val.length x)
    (by
      rintro ⟨done, ns, i⟩ ⟨len, le, sure⟩
      dsimp only at len le sure ⊢
      have mono := @Sure.mono
      have neat := modest.messages
      have keep : Fair ⟨r.message, r.service, r.noun, r.name_field, r.resource_type, r.plural, r.patterns⟩ := fair
      unfold descriptor.field_guards.shape_loop.body
      returned <;> grind) _ ⟨rfl, Nat.zero_le _, by simp⟩
  unfold descriptor.field_guards.shape
  returned [walk]

/-- **Invariant.** The shape of a write is well formed and small. -/
theorem shape_fact {b s r h} (decoded : descriptor.schema.Schema.decode b = .ok (.Ok s)) (fair : Fair r)
    (made : descriptor.field_guards.shape s r = .ok (.Ok h)) :
    Grounded h.messages.val ∧ (∀ ms ∈ h.messages.val, ∀ x ∈ ms.val, x.name.val.length ≤ 67108864) ∧
    (∀ g, Declared h.messages.val g → Key g) ∧ size h.messages.val ≤ 16777216 := by
  have sure := of_ok (walk_spec s r fair (of_ok (decode_spec b) trivial decoded _ rfl)) trivial made _ rfl
  obtain ⟨most, long, few⟩ := SchemaTotalBound.shape_bounds_of_decode decoded made
  have few : size h.messages.val ≤ 16777216 := Nat.le_trans few most
  have big : (16777216 : Nat) + 1 < UScalarTy.Usize.size := by decide
  exact ⟨⟨fun ms hm x hx => (sure ms hm x hx).child, by omega, by omega⟩,
    fun ms hm x hx => (sure ms hm x hx).name,
    fun g ⟨ms, hm, x, hx, hg⟩ => (sure ms hm x hx).key g hg, few⟩
end AuthzProof.ShapeReady
