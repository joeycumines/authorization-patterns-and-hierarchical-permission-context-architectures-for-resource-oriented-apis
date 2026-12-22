module
public import AuthzProof.SchemaSize
public import AuthzProof.Alternation

/-! The texts and records interpretation reads out of a schema, and the
    resources it declares, stay within the descriptor limit. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
set_option linter.deprecated.syntax false
namespace AuthzProof.DescriptorSize
open Triple RequestTree Follow Alternation

/-! ## Text -/

theorem extend_any (v : alloc.vec.Vec Std.U8) (s : Slice Std.U8) :
    ⦃⌜True⌝⦄ alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s ⦃⇓? w => ⌜w.val = v.val ++ s.val⌝⦄ := by
  by_cases room : v.val.length + s.val.length < UScalarTy.Usize.size
  · exact weaken (extend_u8_spec v s) room
  · refine partial_iff.mpr fun _ w e => ?_
    simp [alloc.vec.Vec.extend_from_slice, room] at e

theorem split_any {α : Type} (s : Slice α) (i : Std.Usize) : ⦃⌜True⌝⦄ core.slice.Slice.split_at s i
    ⦃⇓? r => ⌜r.1.val = s.val.take i.val ∧ r.2.val = s.val.drop i.val⌝⦄ := by
  by_cases room : i.val ≤ s.val.length
  · exact weaken (split_at_spec s i) room
  · refine partial_iff.mpr fun _ w e => ?_
    simp [core.slice.Slice.split_at, room] at e

@[spec] theorem vec_clone_spec (v : alloc.vec.Vec Std.U8) {Q : PostCond _ Triple.Shape} :
    ⦃Q.1 v⦄ alloc.vec.CloneVec.clone core.clone.CloneU8 v ⦃Q⦄ := by
  rw [alloc.vec.CloneVec.clone_eq_self_iff.mpr (by intros; rfl)]; exact fun h => h

@[spec] theorem str_bytes_spec (s : Str) {Q : PostCond _ Triple.Shape} :
    ⦃Q.1 s.bytes⦄ core.str.Str.as_bytes s ⦃Q⦄ := fun h => h

attribute [local spec high] extend_any split_any
attribute [local spec] parse_spec bytes_spec text_spec string_spec strings_spec messages_spec option_spec
  merged_spec local_spec oneofs_spec column_spec
attribute [local spec 1] whatever

theorem join_spec (a b : Str) : ⦃⌜True⌝⦄ alloc.string.String.push_str a b
    ⦃⇓? r => ⌜r.bytes.val.length = a.bytes.val.length + b.bytes.val.length⌝⦄ := by
  refine partial_iff.mpr fun _ r run => ?_
  rw [alloc.string.String.push_str_ok_iff.mp run, List.length_append]

theorem split_text (t : Str) (i : Std.Usize) : ⦃⌜True⌝⦄ core.str.Str.split_at t i
    ⦃⇓? r => ⌜r.1.bytes.val.length ≤ t.bytes.val.length ∧ r.2.bytes.val.length ≤ t.bytes.val.length⌝⦄ := by
  refine partial_iff.mpr fun _ r run => ?_
  unfold core.str.Str.split_at at run
  split at run
  · rename_i l h eq
    have ⟨left,right⟩ := of_ok (split_any t.bytes i) trivial eq
    split at run
    · contradiction
    · cases run
      dsimp only at left right
      simp [left, right, Nat.min_le_right]
  all_goals contradiction

theorem from_str (t : Str) {Q : PostCond _ Triple.Shape} :
    ⦃Q.1 t⦄ alloc.string.String.from_str t ⦃Q⦄ := fun h => h

attribute [local spec high] join_spec split_text from_str
theorem dot (h) : (Str.ofBytes [46] h).bytes.val.length = 1 := rfl

theorem qualified_spec (a b : Str) : ⦃⌜True⌝⦄ descriptor.qualified a b
    ⦃⇓? r => ⌜r.bytes.val.length ≤ a.bytes.val.length + 1 + b.bytes.val.length⌝⦄ := by
  unfold descriptor.qualified
  returned <;> grind [dot]

theorem parts_spec (t : Str) : ⦃⌜True⌝⦄ name.parts t
    ⦃⇓? ps => ⌜∀ p ∈ ps.val, p.bytes.val.length ≤ t.bytes.val.length⌝⦄ := by
  have walk := loop_partial
    (body := fun (x : core.slice.iter.Iter Std.U8 × alloc.vec.Vec Str × Std.Usize × Std.Usize) =>
      name.parts_loop.body t x.1 x.2.1 x.2.2.1 x.2.2.2)
    (fun x => ∀ p ∈ x.2.1.val, p.bytes.val.length ≤ t.bytes.val.length)
    (fun o => ∀ p ∈ o.1.val, p.bytes.val.length ≤ t.bytes.val.length)
    (by
      rintro ⟨iter, ps, start, pos⟩ ok
      dsimp only at ok ⊢
      unfold name.parts_loop.body
      returned <;> grind)
  unfold name.parts name.parts_loop
  returned [walk] <;> grind

attribute [local spec] qualified_spec parts_spec

/-! ## Lookups -/

theorem annotation_spec (s f o t n m) : ⦃⌜True⌝⦄ descriptor.schema.imports.Schema.annotation s f o t n m
    ⦃⇓? r => ⌜∀ x, r = .Ok (some x) → Parsed x⌝⦄ := by
  have walk : ∀ iter pkg tags lite a b c d e v names found, Parsed v →
      ⦃⌜True⌝⦄ descriptor.schema.imports.Schema.annotation_loop iter pkg tags lite a b c d e t n m v names found
      ⦃⇓? r => ⌜∀ x, r = .Ok (some x) → Parsed x⌝⦄ := fun iter pkg tags lite a b c d e v names found ok => loop_partial
    (body := fun (x : core.slice.iter.Iter descriptor.schema.Extension × Bool) =>
      descriptor.schema.imports.Schema.annotation_loop.body pkg tags lite a b c d e t n m v names x.1 x.2)
    (fun _ => True) (fun r => ∀ x, r = .Ok (some x) → Parsed x)
    (by
      rintro ⟨iter, found⟩ _
      unfold descriptor.schema.imports.Schema.annotation_loop.body
      returned <;> grind) (iter, found) trivial
  unfold descriptor.schema.imports.Schema.annotation
  returned [walk] <;> grind

theorem message_spec (s n) : ⦃⌜True⌝⦄ descriptor.schema.Schema.message s n
    ⦃⇓? r => ⌜∀ m, r = some m → m ∈ s.messages.val⌝⦄ := by
  have walk := loop_partial (body := fun i => descriptor.schema.Schema.message_loop.body n i)
    (fun i => ∀ m ∈ i.remaining, m ∈ s.messages.val) (fun r => ∀ m, r = some m → m ∈ s.messages.val)
    (by
      intro i ok
      unfold descriptor.schema.Schema.message_loop.body
      returned <;> grind)
  unfold descriptor.schema.Schema.message descriptor.schema.Schema.message_loop
  returned [walk] <;> grind

theorem service_spec (s n) : ⦃⌜True⌝⦄ descriptor.schema.Schema.service s n
    ⦃⇓? r => ⌜∀ m, r = some m → m ∈ s.services.val⌝⦄ := by
  have walk := loop_partial (body := fun i => descriptor.schema.Schema.service_loop.body n i)
    (fun i => ∀ m ∈ i.remaining, m ∈ s.services.val) (fun r => ∀ m, r = some m → m ∈ s.services.val)
    (by
      intro i ok
      unfold descriptor.schema.Schema.service_loop.body
      returned <;> grind)
  unfold descriptor.schema.Schema.service descriptor.schema.Schema.service_loop
  returned [walk] <;> grind

theorem named_spec (m n) : ⦃⌜True⌝⦄ descriptor.schema.Message.named m n
    ⦃⇓? r => ⌜∀ c, r = some c → c ∈ m.fields.val⌝⦄ := by
  have walk := loop_partial (body := fun i => descriptor.schema.Message.named_loop.body n i)
    (fun i => ∀ c ∈ i.remaining, c ∈ m.fields.val) (fun r => ∀ c, r = some c → c ∈ m.fields.val)
    (by
      intro i ok
      unfold descriptor.schema.Message.named_loop.body
      returned <;> grind)
  unfold descriptor.schema.Message.named descriptor.schema.Message.named_loop
  returned [walk] <;> grind

/-! ## Resources -/

theorem pattern_usize (i j : Std.Usize) : (i = j) ↔ i.val = j.val := ⟨fun h => h ▸ rfl, UScalar.val_inj⟩

/-- A declared pattern is at most 256 segments of literals and IDs in turn (§4.2). -/
theorem pattern_spec (t) : ⦃⌜True⌝⦄ domain.Pattern.parse t
    ⦃⇓? o => ⌜∀ q, o = .Ok q → q.atoms.val.length ≤ 256 ∧ Alternates q.atoms.val⌝⦄ := by
  have snoc := @Alternates.snoc
  have walk := loop_partial
    (body := fun (x : core.slice.iter.Iter Str × alloc.vec.Vec domain.Atom × Std.Usize) =>
      domain.Pattern.parse_loop.body x.1 x.2.1 x.2.2)
    (fun x => x.2.1.val.length ≤ 256 ∧ Alternates x.2.1.val)
    (fun o => ∀ q, o = .Ok q → q.atoms.val.length ≤ 256 ∧ Alternates q.atoms.val)
    (by
      rintro ⟨iter, v, n⟩ ⟨ok, turn⟩
      dsimp only at ok turn ⊢
      unfold domain.Pattern.parse_loop.body
      returned
      all_goals try simp only [pattern_usize] at *
      all_goals grind)
  unfold domain.Pattern.parse domain.Pattern.parse_loop
  returned [walk] <;> grind [Alternates]

/-- A resource whose declared texts are short and whose patterns alternate. -/
structure Fair (r : descriptor.Resource) : Prop where
  noun : Short r.noun
  field : Short r.name_field
  plural : Short r.plural
  patterns : Regular r.patterns.val

theorem name_text (h) : (Str.ofBytes [110, 97, 109, 101] h).bytes.val.length = 4 := rfl

syntax "resource_walk" ident ident : tactic
macro_rules
  | `(tactic| resource_walk $f $_g) => `(tactic| (
      intro iter m ty parts pl nf ps hp hl hn regular
      exact loop_partial
        (body := fun (x : core.slice.iter.Iter Str × alloc.vec.Vec domain.Pattern) =>
          $f m ty parts pl nf x.1 x.2)
        (fun x => Regular x.2.val) (fun o => ∀ r, o = .Ok r → Fair r)
        (by
          rintro ⟨iter, ps⟩ turn
          dsimp only at turn ⊢
          have make := @Fair.mk
          unfold $f
          returned [pattern_spec] <;> grind [Short, Regular, name_text, → List.mem_of_getElem?]) (iter, ps) regular))

theorem read_optional_spec (m : Str) (o : descriptor.record.Record) (b) (small : Small o) :
    ⦃⌜True⌝⦄ descriptor.geometry.Resource.read_optional m o b
    ⦃⇓? r => ⌜∀ x, r = .Ok x → Fair x⌝⦄ := by
  have walk0 : ∀ iter m ty (parts : alloc.vec.Vec Str) pl nf ps, (∀ p ∈ parts.val, Short p) → Short pl →
      Short nf → Regular ps.val → ⦃⌜True⌝⦄ descriptor.geometry.Resource.read_optional_loop0 iter m ty parts pl nf ps
      ⦃⇓? o => ⌜∀ r, o = .Ok r → Fair r⌝⦄ := by
    resource_walk descriptor.geometry.Resource.read_optional_loop0.body x
  have walk1 : ∀ iter m ty (parts : alloc.vec.Vec Str) pl nf ps, (∀ p ∈ parts.val, Short p) → Short pl →
      Short nf → Regular ps.val → ⦃⌜True⌝⦄ descriptor.geometry.Resource.read_optional_loop1 iter m ty parts pl nf ps
      ⦃⇓? o => ⌜∀ r, o = .Ok r → Fair r⌝⦄ := by
    resource_walk descriptor.geometry.Resource.read_optional_loop1.body x
  have walk2 : ∀ iter m ty (parts : alloc.vec.Vec Str) pl nf ps, (∀ p ∈ parts.val, Short p) → Short pl →
      Short nf → Regular ps.val → ⦃⌜True⌝⦄ descriptor.geometry.Resource.read_optional_loop2 iter m ty parts pl nf ps
      ⦃⇓? o => ⌜∀ r, o = .Ok r → Fair r⌝⦄ := by
    resource_walk descriptor.geometry.Resource.read_optional_loop2.body x
  unfold descriptor.geometry.Resource.read_optional
  returned [walk0, walk1, walk2] <;> grind [Short, Regular]

theorem read_spec (m o) (small : Small o) : ⦃⌜True⌝⦄ descriptor.geometry.Resource.read m o
    ⦃⇓? r => ⌜∀ x, r = .Ok x → Fair x⌝⦄ := read_optional_spec m o true small
end AuthzProof.DescriptorSize
