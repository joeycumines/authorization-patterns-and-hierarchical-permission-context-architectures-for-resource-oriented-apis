module
public import AuthzProof.RequestTree
public import AuthzProof.DescriptorLimits
public import AuthzProof.DescriptorFrames
public import AuthzProof.Follow

/-! Every text, option value and annotation read from a descriptor is at most
    as long as the largest descriptor, 16 MiB. The limit comes from parsing:
    no record is read from a longer input. -/
@[expose] public section
open Aeneas.Bounded authz Std.Do
set_option linter.deprecated.syntax false
namespace AuthzProof.DescriptorSize
open Triple RequestTree Follow

theorem whatever {α : Type} (x : Aeneas.Bounded.Result α) : ⦃⌜True⌝⦄ x ⦃⇓? _ => ⌜True⌝⦄ := any x

theorem parse_spec (s : Slice Std.U8) :
    ⦃⌜True⌝⦄ descriptor.record.Record.parse s ⦃⇓? r => ⌜∀ x, r = .Ok x → Parsed x⌝⦄ := by
  refine partial_iff.mpr fun _ r e x same => ?_
  subst same
  obtain ⟨most, cost⟩ := SchemaTotalBound.record_parse_bound e
  refine ⟨fun f mem b v => ?_, Nat.le_trans (count_le _) (Nat.le_trans cost most)⟩
  have := cost_le mem
  simp only [SchemaTotalBound.fieldCost, v] at this
  exact Nat.le_trans (by omega) (Nat.le_trans cost most)

theorem payload_spec (f : wire.Field) (n : Std.U32) :
    ⦃⌜True⌝⦄ descriptor.record.Field.payload f n ⦃⇓? _ => ⌜True⌝⦄ := any _

theorem bytes_spec (f : wire.Field) :
    ⦃⌜True⌝⦄ descriptor.record.bytes f ⦃⇓? r => ⌜∀ b, r = .Ok b → f.value = .Bytes b⌝⦄ := by
  unfold descriptor.record.bytes
  returned <;> grind

attribute [local spec] parse_spec payload_spec bytes_spec

@[spec] theorem from_utf8_spec (bs : alloc.vec.Vec Std.U8) :
    ⦃⌜True⌝⦄ alloc.string.String.from_utf8 bs
    ⦃⇓ r => ⌜match r with
      | .Ok text => text.bytes = bs
      | .Err _ => True⌝⦄ := by
  refine total_iff.mpr fun _ => ?_
  obtain ⟨r, result⟩ := alloc.string.String.from_utf8_total bs
  refine ⟨r, result, ?_⟩
  cases r with
  | Ok text => exact (alloc.string.String.from_utf8_ok_iff.mp result).1
  | Err _ => trivial

@[spec] theorem empty_string {Q : PostCond _ Triple.Shape} :
    ⦃Q.1 (Str.ofBytes [])⦄ alloc.string.String.new ⦃Q⦄ := fun h => h

attribute [local spec] from_utf8_spec empty_string

theorem text_spec (f : wire.Field) :
    ⦃⌜True⌝⦄ descriptor.record.text f
    ⦃⇓? r => ⌜∀ t, r = .Ok t → ∃ b, f.value = .Bytes b ∧ t.bytes.val = b.val⌝⦄ := by
  unfold descriptor.record.text
  returned <;> grind

attribute [local spec] text_spec

theorem no_bytes (a b) : (Str.ofBytes [] a b).bytes.val = [] := rfl

theorem string_spec (r : descriptor.record.Record) (n : Std.U32) (small : Small r) :
    ⦃⌜True⌝⦄ descriptor.record.Record.string r n ⦃⇓? o => ⌜∀ t, o = .Ok t → Short t⌝⦄ := by
  have walk := loop_partial
    (body := fun (s : core.slice.iter.Iter wire.Field × Str) =>
      descriptor.record.Record.string_loop.body n s.1 s.2)
    (fun s => (∀ f ∈ s.1.remaining, f ∈ r.fields.val) ∧ Short s.2)
    (fun o => ∀ t, o = .Ok t → Short t)
    (by
      rintro ⟨iter, v⟩ ⟨inv, short⟩
      dsimp only at inv short ⊢
      unfold descriptor.record.Record.string_loop.body
      returned <;> grind [Small, Short])
  unfold descriptor.record.Record.string descriptor.record.Record.string_loop
  returned [walk] <;> grind [Short, no_bytes, alloc.string.String.new, alloc.vec.Vec.new, Str.ofBytes]

theorem strings_spec (r : descriptor.record.Record) (n : Std.U32) (small : Small r) :
    ⦃⌜True⌝⦄ descriptor.record.Record.strings r n
    ⦃⇓? o => ⌜∀ ts, o = .Ok ts → ∀ t ∈ ts.val, Short t⌝⦄ := by
  have walk := loop_partial
    (body := fun (s : core.slice.iter.Iter wire.Field × alloc.vec.Vec Str) =>
      descriptor.record.Record.strings_loop.body n s.1 s.2)
    (fun s => (∀ f ∈ s.1.remaining, f ∈ r.fields.val) ∧ ∀ t ∈ s.2.val, Short t)
    (fun o => ∀ ts, o = .Ok ts → ∀ t ∈ ts.val, Short t)
    (by
      rintro ⟨iter, v⟩ ⟨inv, short⟩
      dsimp only at inv short ⊢
      unfold descriptor.record.Record.strings_loop.body
      returned <;> grind [Small, Short])
  unfold descriptor.record.Record.strings descriptor.record.Record.strings_loop
  returned [walk] <;> grind [Short, no_bytes, alloc.string.String.new, alloc.vec.Vec.new, Str.ofBytes]

theorem messages_spec (r : descriptor.record.Record) (n : Std.U32) :
    ⦃⌜True⌝⦄ descriptor.record.Record.messages r n
    ⦃⇓? o => ⌜∀ rs, o = .Ok rs → rs.val.length ≤ r.fields.val.length ∧ ∀ x ∈ rs.val, Parsed x⌝⦄ := by
  have walk := loop_partial
    (body := fun (s : core.slice.iter.Iter wire.Field × alloc.vec.Vec descriptor.record.Record) =>
      descriptor.record.Record.messages_loop.body n s.1 s.2)
    (fun s => s.2.val.length + s.1.remaining.length ≤ r.fields.val.length ∧ ∀ x ∈ s.2.val, Parsed x)
    (fun o => ∀ rs, o = .Ok rs → rs.val.length ≤ r.fields.val.length ∧ ∀ x ∈ rs.val, Parsed x)
    (by
      rintro ⟨iter, v⟩ ⟨inv, short⟩
      dsimp only at inv short ⊢
      unfold descriptor.record.Record.messages_loop.body
      returned <;> grind)
  unfold descriptor.record.Record.messages descriptor.record.Record.messages_loop
  returned [walk] <;> grind

theorem option_spec (r : descriptor.record.Record) (n : Std.U32) :
    ⦃⌜True⌝⦄ descriptor.record.Record.option r n
    ⦃⇓? o => ⌜∀ x, o = .Ok (some x) → Parsed x⌝⦄ := by
  have walk := loop_partial
    (body := fun (s : core.slice.iter.Iter wire.Field × Option descriptor.record.Record) =>
      descriptor.record.Record.option_loop.body n s.1 s.2)
    (fun s => ∀ x, s.2 = some x → Parsed x)
    (fun o => ∀ x, o = .Ok (some x) → Parsed x)
    (by
      rintro ⟨iter, v⟩ inv
      dsimp only at inv ⊢
      unfold descriptor.record.Record.option_loop.body
      returned <;> grind)
  unfold descriptor.record.Record.option descriptor.record.Record.option_loop
  returned [walk] <;> grind
attribute [local spec] string_spec strings_spec messages_spec option_spec
attribute [local spec 1] whatever

theorem extend_fields_spec (v : alloc.vec.Vec wire.Field) (s : Slice wire.Field) :
    ⦃⌜True⌝⦄ alloc.vec.Vec.extend_from_slice wire.Field.Insts.CoreCloneClone v s
    ⦃⇓? w => ⌜w.val = v.val ++ s.val⌝⦄ := by
  refine partial_iff.mpr fun _ w e => ?_
  by_cases room : v.val.length + s.val.length < UScalarTy.Usize.size
  · rw [alloc.vec.Vec.extend_from_slice_of_identity (out := ⟨v.val ++ s.val, by simpa using room⟩)
      (fun x _ => DescriptorFrames.RecordMerged.fieldClone x) room rfl] at e
    cases e; rfl
  · simp [alloc.vec.Vec.extend_from_slice, room] at e

attribute [local spec] extend_fields_spec

theorem merged_spec (r : descriptor.record.Record) (n : Std.U32) :
    ⦃⌜True⌝⦄ descriptor.record.Record.merged r n ⦃⇓? o => ⌜∀ x, o = .Ok x → Small x⌝⦄ := by
  have walk := loop_partial
    (body := fun (s : core.slice.iter.Iter wire.Field × alloc.vec.Vec wire.Field) =>
      descriptor.record.Record.merged_loop.body n s.1 s.2)
    (fun s => ∀ f ∈ s.2.val, ∀ b, f.value = .Bytes b → b.val.length ≤ limit)
    (fun o => ∀ x, o = .Ok x → Small x)
    (by
      rintro ⟨iter, v⟩ inv
      dsimp only at inv ⊢
      unfold descriptor.record.Record.merged_loop.body
      returned <;> grind [Small, Parsed])
  unfold descriptor.record.Record.merged descriptor.record.Record.merged_loop
  returned [walk] <;> grind

attribute [local spec] merged_spec

theorem local_spec (r : descriptor.record.Record) (small : Small r) :
    ⦃⌜True⌝⦄ descriptor.schema.local r ⦃⇓? o => ⌜∀ t, o = .Ok t → Short t⌝⦄ := by
  unfold descriptor.schema.local
  returned <;> grind

attribute [local spec] local_spec

/-- A field whose name, oneof and options are no longer than a descriptor. -/
structure Tidy (c : descriptor.schema.Column) : Prop where
  name : Short c.name
  oneof : ∀ o, c.real_oneof = some o → Short o
  options : Small c.options

@[local spec] theorem add_name_any (t n e) : ⦃⌜True⌝⦄ descriptor.schema.add_name t n e ⦃⇓? _ => ⌜True⌝⦄ := any _

theorem oneofs_spec (r : descriptor.record.Record) (names) :
    ⦃⌜True⌝⦄ descriptor.schema.fields.oneofs r names
    ⦃⇓? o => ⌜∀ ts, o.1 = .Ok ts → ∀ t ∈ ts.val, Short t⌝⦄ := by
  have walk : ∀ (from' : core.slice.iter.Iter descriptor.record.Record) (_ : ∀ x ∈ from'.remaining, Small x) names oneofs
      (_ : ∀ t ∈ oneofs.val, Short t),
      ⦃⌜True⌝⦄ descriptor.schema.fields.oneofs_loop from' names oneofs
      ⦃⇓? o => ⌜∀ ts, o.1 = .Ok ts → ∀ t ∈ ts.val, Short t⌝⦄ := fun from' small names oneofs short => loop_partial
    (body := fun (s : core.slice.iter.Iter descriptor.record.Record × descriptor.schema.table.Table × alloc.vec.Vec Str) =>
      descriptor.schema.fields.oneofs_loop.body s.1 s.2.1 s.2.2)
    (fun s => (∀ x ∈ s.1.remaining, Small x) ∧ ∀ t ∈ s.2.2.val, Short t)
    (fun o => ∀ ts, o.1 = .Ok ts → ∀ t ∈ ts.val, Short t)
    (by
      rintro ⟨iter, names, v⟩ ⟨inv, short⟩
      dsimp only at inv short ⊢
      unfold descriptor.schema.fields.oneofs_loop.body
      returned <;> grind) (from', names, oneofs) ⟨small, short⟩
  unfold descriptor.schema.fields.oneofs
  returned [walk] <;> grind [Parsed]

instance : Carry (Option Str) := ⟨fun x => ∀ t, x = some t → Short t⟩

theorem merged_fact {r x : descriptor.record.Record} {n}
    (e : descriptor.record.Record.merged r n = .ok (.Ok x)) : Small x :=
  of_ok (merged_spec r n) trivial e _ rfl
theorem index_fact {v : Slice α} {i : Std.Usize} {x} (e : Slice.index_usize v i = .ok x) : x ∈ v.val := by
  obtain ⟨h, rfl⟩ := Slice.index_usize_eq_ok_iff.mp e
  exact List.getElem_mem h

theorem column_spec (r : descriptor.record.Record) (f ones p e) (small : Small r)
    (short : ∀ t ∈ ones.val, Short t) :
    ⦃⌜True⌝⦄ descriptor.schema.fields.Column.read r f ones p e
    ⦃⇓? o => ⌜∀ c, o = .Ok c → Tidy c⌝⦄ := by
  refine partial_iff.mpr fun _ o h c same => ?_
  subst same
  unfold descriptor.schema.fields.Column.read at h
  follow h
  all_goals first
    | exact trivial
    | (cases h; constructor)
    | skip
  all_goals simp only [Carry.holds] at *
  all_goals grind [→ branch_continue, → local_fact, → merged_fact, → index_fact, textClone]
end AuthzProof.DescriptorSize
