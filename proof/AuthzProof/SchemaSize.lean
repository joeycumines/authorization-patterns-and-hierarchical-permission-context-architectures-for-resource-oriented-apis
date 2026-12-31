module
public import AuthzProof.DescriptorSize

/-! Every message type and service a descriptor declares keeps names, options
    and annotations within the descriptor limit. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
set_option linter.deprecated.syntax false
namespace AuthzProof.DescriptorSize
open Triple RequestTree Follow
attribute [local spec 1] whatever

theorem enums_spec (s r t n b) : ⦃⌜True⌝⦄ descriptor.schema.fields.Schema.read_enums s r t n b
    ⦃⇓? o => ⌜o.2.messages = s.messages ∧ o.2.services = s.services⌝⦄ := by
  have walk := loop_partial
    (body := fun (x : core.slice.iter.Iter descriptor.record.Record × descriptor.schema.Schema) =>
      descriptor.schema.fields.Schema.read_enums_loop.body r b x.1 x.2)
    (fun x => x.2.messages = s.messages ∧ x.2.services = s.services)
    (fun o => o.2.messages = s.messages ∧ o.2.services = s.services)
    (by
      rintro ⟨iter, v⟩ same
      dsimp only at same ⊢
      unfold descriptor.schema.fields.Schema.read_enums_loop.body
      returned <;> grind)
  unfold descriptor.schema.fields.Schema.read_enums descriptor.schema.fields.Schema.read_enums_loop
  returned [walk] <;> grind

theorem extensions_spec (s f parent r n b p) : ⦃⌜True⌝⦄ descriptor.schema.fields.Schema.read_extensions s f parent r n b p
    ⦃⇓? o => ⌜o.2.messages = s.messages ∧ o.2.services = s.services⌝⦄ := by
  have walk := loop_partial
    (body := fun (x : core.slice.iter.Iter descriptor.record.Record × descriptor.schema.Schema) =>
      descriptor.schema.fields.Schema.read_extensions_loop.body f parent b p x.1 x.2)
    (fun x => x.2.messages = s.messages ∧ x.2.services = s.services)
    (fun o => o.2.messages = s.messages ∧ o.2.services = s.services)
    (by
      rintro ⟨iter, v⟩ same
      dsimp only at same ⊢
      unfold descriptor.schema.fields.Schema.read_extensions_loop.body
      returned <;> grind)
  unfold descriptor.schema.fields.Schema.read_extensions descriptor.schema.fields.Schema.read_extensions_loop
  returned [walk] <;> grind

attribute [local spec] parse_spec bytes_spec text_spec string_spec strings_spec messages_spec option_spec
  merged_spec local_spec oneofs_spec column_spec

/-- A decoded message type with tidy fields. -/
def Neat (m : descriptor.schema.Message) : Prop := Small m.options ∧ ∀ c ∈ m.fields.val, Tidy c

/-- A service whose options and methods' options are small. -/
def Plain (s : descriptor.schema.Service) : Prop := Small s.options ∧ ∀ r ∈ s.methods.val, Small r.options

/-- What decoding keeps of every message type and service. -/
structure Modest (s : descriptor.schema.Schema) : Prop where
  messages : ∀ m ∈ s.messages.val, Neat m
  services : ∀ v ∈ s.services.val, Plain v

theorem Modest.same {s t : descriptor.schema.Schema} (h : Modest s) (m : t.messages = s.messages)
    (v : t.services = s.services) : Modest t := ⟨m ▸ h.messages, v ▸ h.services⟩

theorem columns_spec (r f p) : ⦃⌜True⌝⦄ descriptor.schema.fields.columns r f p
    ⦃⇓? o => ⌜∀ cs, o = .Ok cs → ∀ c ∈ cs.val, Tidy c⌝⦄ := by
  have walk : ∀ (iter : core.slice.iter.Iter descriptor.record.Record) names numbers ones members cs, (∀ x ∈ iter.remaining, Small x) →
      (∀ t ∈ ones.val, Short t) → (∀ c ∈ cs.val, Tidy c) →
      ⦃⌜True⌝⦄ descriptor.schema.fields.columns_loop iter f p names numbers ones members cs
      ⦃⇓? o => ⌜∀ cs, o = .Ok cs → ∀ c ∈ cs.val, Tidy c⌝⦄ := fun iter names numbers ones members cs small short tidy => loop_partial
    (body := fun (s : core.slice.iter.Iter descriptor.record.Record × descriptor.schema.table.Table × descriptor.schema.table.Table ×
        alloc.vec.Vec descriptor.schema.Column) =>
      descriptor.schema.fields.columns_loop.body f p ones members s.1 s.2.1 s.2.2.1 s.2.2.2)
    (fun s => (∀ x ∈ s.1.remaining, Small x) ∧ ∀ c ∈ s.2.2.2.val, Tidy c)
    (fun o => ∀ cs, o = .Ok cs → ∀ c ∈ cs.val, Tidy c)
    (by
      rintro ⟨iter, names, numbers, v⟩ ⟨inv, tidy⟩
      dsimp only at inv tidy ⊢
      unfold descriptor.schema.fields.columns_loop.body
      returned <;> grind) (iter, names, numbers, cs) ⟨small, tidy⟩
  unfold descriptor.schema.fields.columns
  returned [walk] <;> grind [Parsed]

/-- Nested declarations still to read. -/
def Waiting (ds : List descriptor.schema.fields.Declaration) : Prop := ∀ d ∈ ds, Small d.record

theorem enqueue_spec (next : alloc.vec.Vec descriptor.schema.fields.Declaration) (t f r n)
    (wait : Waiting next.val) :
    ⦃⌜True⌝⦄ descriptor.schema.fields.enqueue next t f r n ⦃⇓? o => ⌜Waiting o.2.val⌝⦄ := by
  have walk := loop_partial
    (body := fun (s : core.slice.iter.Iter wire.Field × alloc.vec.Vec descriptor.schema.fields.Declaration) =>
      descriptor.schema.fields.enqueue_loop.body t f n s.1 s.2)
    (fun s => Waiting s.2.val) (fun o => Waiting o.2.val)
    (by
      rintro ⟨iter, v⟩ wait
      dsimp only at wait ⊢
      unfold descriptor.schema.fields.enqueue_loop.body
      returned <;> grind [Waiting, Parsed])
  unfold descriptor.schema.fields.enqueue descriptor.schema.fields.enqueue_loop
  returned [walk] <;> grind

attribute [local spec] columns_spec enqueue_spec enums_spec extensions_spec

theorem level_spec (s f) (l : Slice descriptor.schema.fields.Declaration) (b p d) (ok : Modest s)
    (wait : Waiting l.val) :
    ⦃⌜True⌝⦄ descriptor.schema.fields.Schema.read_level s f l b p d
    ⦃⇓? o => ⌜(∀ n, o.1 = .Ok n → Waiting n.val) ∧ (∀ n, o.1 = .Ok n → Modest o.2)⌝⦄ := by
  have walk := loop_partial
    (body := fun (x : core.slice.iter.Iter descriptor.schema.fields.Declaration × descriptor.schema.Schema ×
        alloc.vec.Vec descriptor.schema.fields.Declaration) =>
      descriptor.schema.fields.Schema.read_level_loop.body f b p d x.1 x.2.1 x.2.2)
    (fun x => Waiting x.1.remaining ∧ Modest x.2.1 ∧ Waiting x.2.2.val)
    (fun o => (∀ n, o.1 = .Ok n → Waiting n.val) ∧ (∀ n, o.1 = .Ok n → Modest o.2))
    (by
      rintro ⟨iter, v, next⟩ ⟨small, ok, wait⟩
      dsimp only at small ok wait ⊢
      have make := @Modest.mk
      unfold descriptor.schema.fields.Schema.read_level_loop.body
      returned <;> grind [Waiting, Neat, Modest.messages, Modest.services])
  unfold descriptor.schema.fields.Schema.read_level descriptor.schema.fields.Schema.read_level_loop
  returned [walk] <;> grind [Waiting]

attribute [local spec] level_spec

theorem types_spec (s f t r b p) (ok : Modest s) :
    ⦃⌜True⌝⦄ descriptor.schema.fields.Schema.read_types s f t r b p
    ⦃⇓? o => ⌜o.1 = .Ok () → Modest o.2⌝⦄ := by
  have walk : ∀ s l d, Modest s → Waiting l.val →
      ⦃⌜True⌝⦄ descriptor.schema.fields.Schema.read_types_loop s f b p l d
      ⦃⇓? o => ⌜o.1 = .Ok () → Modest o.2⌝⦄ := fun s l d ok wait => loop_partial
    (body := fun (x : descriptor.schema.Schema × alloc.vec.Vec descriptor.schema.fields.Declaration × Std.Usize) =>
      descriptor.schema.fields.Schema.read_types_loop.body f b p x.1 x.2.1 x.2.2)
    (fun x => Modest x.1 ∧ Waiting x.2.1.val) (fun o => o.1 = .Ok () → Modest o.2)
    (by
      rintro ⟨s, l, d⟩ ⟨ok, wait⟩
      dsimp only at ok wait ⊢
      unfold descriptor.schema.fields.Schema.read_types_loop.body
      returned <;> grind) (s, l, d) ⟨ok, wait⟩
  have keep := @Modest.same
  unfold descriptor.schema.fields.Schema.read_types
  returned [walk] <;> grind [Waiting]

theorem methods_spec (r) : ⦃⌜True⌝⦄ descriptor.schema.files.methods r
    ⦃⇓? o => ⌜∀ ms, o = .Ok ms → ∀ m ∈ ms.val, Small m.options⌝⦄ := by
  have walk : ∀ (iter : core.slice.iter.Iter descriptor.record.Record) ms ns, (∀ x ∈ iter.remaining, Small x) →
      (∀ m ∈ ms.val, Small m.options) → ⦃⌜True⌝⦄ descriptor.schema.files.methods_loop iter ms ns
      ⦃⇓? o => ⌜∀ ms, o = .Ok ms → ∀ m ∈ ms.val, Small m.options⌝⦄ := fun iter ms ns small ok => loop_partial
    (body := fun (x : core.slice.iter.Iter descriptor.record.Record × alloc.vec.Vec descriptor.schema.Rpc ×
        descriptor.schema.table.Table) =>
      descriptor.schema.files.methods_loop.body x.1 x.2.1 x.2.2)
    (fun x => (∀ y ∈ x.1.remaining, Small y) ∧ ∀ m ∈ x.2.1.val, Small m.options)
    (fun o => ∀ ms, o = .Ok ms → ∀ m ∈ ms.val, Small m.options)
    (by
      rintro ⟨iter, ms, ns⟩ ⟨small, ok⟩
      dsimp only at small ok ⊢
      unfold descriptor.schema.files.methods_loop.body
      returned <;> grind) (iter, ms, ns) ⟨small, ok⟩
  unfold descriptor.schema.files.methods
  returned [walk] <;> grind [Parsed]

attribute [local spec] types_spec methods_spec

theorem services_spec (s f t r) (ok : Modest s) :
    ⦃⌜True⌝⦄ descriptor.schema.files.Schema.read_services s f t r
    ⦃⇓? o => ⌜o.1 = .Ok () → Modest o.2⌝⦄ := by
  have walk : ∀ (iter : core.slice.iter.Iter descriptor.record.Record) s, (∀ x ∈ iter.remaining, Small x) →
      Modest s → ⦃⌜True⌝⦄ descriptor.schema.files.Schema.read_services_loop iter s f t
      ⦃⇓? o => ⌜o.1 = .Ok () → Modest o.2⌝⦄ := fun iter s small ok => loop_partial
    (body := fun (x : core.slice.iter.Iter descriptor.record.Record × descriptor.schema.Schema) =>
      descriptor.schema.files.Schema.read_services_loop.body f t x.1 x.2)
    (fun x => (∀ y ∈ x.1.remaining, Small y) ∧ Modest x.2) (fun o => o.1 = .Ok () → Modest o.2)
    (by
      rintro ⟨iter, s⟩ ⟨small, ok⟩
      dsimp only at small ok ⊢
      have make := @Modest.mk
      unfold descriptor.schema.files.Schema.read_services_loop.body
      returned <;> grind [Plain, Modest.messages, Modest.services]) (iter, s) ⟨small, ok⟩
  unfold descriptor.schema.files.Schema.read_services
  returned [walk] <;> grind [Parsed]

attribute [local spec] services_spec

theorem file_spec (s b) (ok : Modest s) :
    ⦃⌜True⌝⦄ descriptor.schema.files.Schema.read_file s b ⦃⇓? o => ⌜o.1 = .Ok () → Modest o.2⌝⦄ := by
  have keep := @Modest.same
  unfold descriptor.schema.files.Schema.read_file
  returned <;> grind

attribute [local spec] file_spec

/-- Every message type and service of a decoded schema is small. -/
theorem decode_spec (b tags) : ⦃⌜True⌝⦄ descriptor.schema.Schema.decode b tags
    ⦃⇓? o => ⌜∀ s, o = .Ok s → Modest s⌝⦄ := by
  have walk : ∀ iter s, Modest s → ⦃⌜True⌝⦄ descriptor.schema.Schema.decode_loop iter s
      ⦃⇓? o => ⌜∀ s, o = .Ok s → Modest s⌝⦄ := fun iter s ok => loop_partial
    (body := fun (x : core.slice.iter.Iter wire.Field × descriptor.schema.Schema) =>
      descriptor.schema.Schema.decode_loop.body x.1 x.2)
    (fun x => Modest x.2) (fun o => ∀ s, o = .Ok s → Modest s)
    (by
      rintro ⟨iter, s⟩ ok
      dsimp only at ok ⊢
      unfold descriptor.schema.Schema.decode_loop.body
      returned <;> first | (rintro _ ⟨⟩; exact ok.same rfl rfl) | grind) (iter, s) ok
  have empty_ : ⦃⌜True⌝⦄ descriptor.schema.Schema.empty tags ⦃⇓? s => ⌜Modest s⌝⦄ := by
    unfold descriptor.schema.Schema.empty
    returned
    all_goals exact ⟨by simp, by simp⟩
  unfold descriptor.schema.Schema.decode
  returned [walk, empty_]
  all_goals first
    | exact ⟨by simp, by simp⟩
    | grind
end AuthzProof.DescriptorSize
