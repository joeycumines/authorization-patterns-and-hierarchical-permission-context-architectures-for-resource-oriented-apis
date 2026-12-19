module
public import AuthzProof.MethodReady
public import AuthzProof.CatalogSize

/-! An interpreted catalog holds only methods that are ready for binding.

Everything here is about what interpretation returns when it returns a catalog. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
set_option linter.deprecated.syntax false
namespace AuthzProof.CatalogReady
open Triple RequestTree Follow DescriptorSize ShapeReady MethodParts MethodReady
open BindingParts (Ready)

/-! ## Patterns -/

section
attribute [local spec high] extend_any split_any slice_any DescriptorSize.parts_spec
attribute [local spec 1] whatever

/-- Patterns no longer than the parser allows. -/
def Brief (ps : alloc.vec.Vec domain.Pattern) : Prop := ∀ q ∈ ps.val, q.atoms.val.length ≤ 256

theorem usize_eq (i j : Std.Usize) : (i = j) ↔ i.val = j.val := ⟨fun h => h ▸ rfl, UScalar.val_inj⟩

theorem pattern_spec (t) : ⦃⌜True⌝⦄ descriptor.geometry.Pattern.parse t
    ⦃⇓? o => ⌜∀ q, o = .Ok q → q.atoms.val.length ≤ 256⌝⦄ := by
  have walk := loop_partial
    (body := fun (x : core.slice.iter.Iter name.Text × alloc.vec.Vec domain.Atom × Std.Usize) =>
      descriptor.geometry.Pattern.parse_loop.body x.1 x.2.1 x.2.2)
    (fun x => x.2.1.val.length ≤ 256) (fun o => ∀ q, o = .Ok q → q.atoms.val.length ≤ 256)
    (by
      rintro ⟨iter, v, n⟩ ok
      dsimp only at ok ⊢
      unfold descriptor.geometry.Pattern.parse_loop.body
      returned
      all_goals try simp only [usize_eq] at *
      all_goals grind)
  unfold descriptor.geometry.Pattern.parse descriptor.geometry.Pattern.parse_loop
  returned [walk] <;> grind

syntax "brief_walk" ident ident : tactic
macro_rules
  | `(tactic| brief_walk $f $g) => `(tactic| (
      intro iter m ty parts pl nf ps hp
      exact loop_partial
        (body := fun (x : core.slice.iter.Iter name.Text × alloc.vec.Vec domain.Pattern) =>
          $f m ty parts pl nf x.1 x.2)
        (fun x => Brief x.2) (fun o => ∀ r, o = .Ok r → Brief r.patterns)
        (by
          rintro ⟨iter, ps⟩ ok
          dsimp only at ok ⊢
          unfold $f
          returned [pattern_spec] <;> grind [Brief]) (iter, ps) hp))

theorem patterns_spec (m o b) : ⦃⌜True⌝⦄ descriptor.geometry.Resource.read_optional m o b
    ⦃⇓? r => ⌜∀ x, r = .Ok x → Brief x.patterns⌝⦄ := by
  have walk0 : ∀ iter m ty parts pl nf ps, Brief ps →
      ⦃⌜True⌝⦄ descriptor.geometry.Resource.read_optional_loop0 iter m ty parts pl nf ps
      ⦃⇓? o => ⌜∀ r, o = .Ok r → Brief r.patterns⌝⦄ := by
    brief_walk descriptor.geometry.Resource.read_optional_loop0.body x
  have walk1 : ∀ iter m ty parts pl nf ps, Brief ps →
      ⦃⌜True⌝⦄ descriptor.geometry.Resource.read_optional_loop1 iter m ty parts pl nf ps
      ⦃⇓? o => ⌜∀ r, o = .Ok r → Brief r.patterns⌝⦄ := by
    brief_walk descriptor.geometry.Resource.read_optional_loop1.body x
  have walk2 : ∀ iter m ty parts pl nf ps, Brief ps →
      ⦃⌜True⌝⦄ descriptor.geometry.Resource.read_optional_loop2 iter m ty parts pl nf ps
      ⦃⇓? o => ⌜∀ r, o = .Ok r → Brief r.patterns⌝⦄ := by
    brief_walk descriptor.geometry.Resource.read_optional_loop2.body x
  have walk3 : ∀ iter m ty parts pl nf ps, Brief ps →
      ⦃⌜True⌝⦄ descriptor.geometry.Resource.read_optional_loop3 iter m ty parts pl nf ps
      ⦃⇓? o => ⌜∀ r, o = .Ok r → Brief r.patterns⌝⦄ := by
    brief_walk descriptor.geometry.Resource.read_optional_loop3.body x
  unfold descriptor.geometry.Resource.read_optional
  returned [walk0, walk1, walk2, walk3] <;> grind [Brief]

end

attribute [local spec high] extend_any split_any slice_any string_spec strings_spec annotation_spec
  messages_spec option_spec merged_spec message_spec service_spec qualified_spec join_spec named_spec
attribute [local spec] MethodReady.residual_spec
attribute [local spec 1] whatever
attribute [local grind →] List.mem_of_getElem?

theorem small {r : descriptor.record.Record} (h : Parsed r) : Small r := h.1
attribute [local grind ←] small

variable {bytes : Slice Std.U8} {s : descriptor.schema.Schema}

/-! ## One method -/

section
variable (decoded : descriptor.schema.Schema.decode bytes = .ok (.Ok s)) (modest : Modest s)
include decoded modest

theorem standard_spec (v r p) (o : descriptor.record.Record) (rs : Slice descriptor.Resource)
    (fair : ∀ r ∈ rs.val, Fair r) : ⦃⌜True⌝⦄ descriptor.register.Schema.read_standard s v r p o rs
    ⦃⇓? o => ⌜∀ m, o = .Ok m → Ready m⌝⦄ :=
  partial_iff.mpr fun _ _ e => standard_fact decoded modest e fair

set_option maxHeartbeats 2000000 in
theorem method_spec (v : descriptor.schema.Service) (r b) (rs ws : Slice descriptor.Resource) (a)
    (fair : ∀ r ∈ rs.val, Fair r) (fair' : ∀ r ∈ ws.val, Fair r) :
    ⦃⌜True⌝⦄ descriptor.register.Schema.method s v r b rs ws a ⦃⇓? o => ⌜∀ m, o = .Ok m → Ready m⌝⦄ := by
  have standard := fun v r p o => standard_spec decoded modest v r p o rs fair
  have declared := fun v r p o b (k : Parsed o) => declared_spec decoded modest v r p o b ws a k fair'
  have residual := @Made.residual
  unfold descriptor.register.Schema.method
  returned [standard, declared] <;> grind [Parsed]

theorem imported_spec (e : descriptor.register.ImportedEntry) (rs : Slice descriptor.Resource) (a)
    (parsed : ∀ o, e.authz = some o → Parsed o) (fair : ∀ r ∈ rs.val, Fair r) :
    ⦃⌜True⌝⦄ descriptor.register.Schema.resolve_imported_method s e rs a
    ⦃⇓? o => ⌜∀ m, o = .Ok m → Ready m⌝⦄ := by
  have declared := fun v r p o b (k : Parsed o) => declared_spec decoded modest v r p o b rs a k fair
  have residual := @Made.residual
  unfold descriptor.register.Schema.resolve_imported_method
  returned [declared] <;> grind [Parsed]

/-! ## All methods -/

theorem service_methods_spec (v : descriptor.schema.Service) (b) (rs ws : Slice descriptor.Resource) (a)
    (ms : alloc.vec.Vec descriptor.Method) (fair : ∀ r ∈ rs.val, Fair r) (fair' : ∀ r ∈ ws.val, Fair r)
    (ready : ∀ m ∈ ms.val, Ready m) :
    ⦃⌜True⌝⦄ descriptor.register.add_service_methods s v b rs ws a ms ⦃⇓? o => ⌜∀ m ∈ o.2.val, Ready m⌝⦄ := by
  have one := fun v r => method_spec decoded modest v r b rs ws a fair fair'
  have walk := loop_partial
    (body := fun (x : alloc.vec.Vec descriptor.Method × Std.Usize) =>
      descriptor.register.add_service_methods_loop.body s v b rs ws a x.1 x.2)
    (fun x => ∀ m ∈ x.1.val, Ready m) (fun o => ∀ m ∈ o.2.val, Ready m)
    (by
      rintro ⟨ms, i⟩ ok
      dsimp only at ok ⊢
      unfold descriptor.register.add_service_methods_loop.body
      returned [one] <;> grind)
  unfold descriptor.register.add_service_methods descriptor.register.add_service_methods_loop
  returned [walk] <;> grind

/-- Every imported entry's options came from bytes. -/
def Entry (e : descriptor.register.ImportedEntry) : Prop := ∀ o, e.authz = some o → Parsed o

theorem imports_spec (es : Slice descriptor.register.ImportedEntry) (rs : Slice descriptor.Resource) (a)
    (ms : alloc.vec.Vec descriptor.Method) (entries : ∀ e ∈ es.val, Entry e) (fair : ∀ r ∈ rs.val, Fair r)
    (ready : ∀ m ∈ ms.val, Ready m) :
    ⦃⌜True⌝⦄ descriptor.register.resolve_imports s es rs a ms ⦃⇓? o => ⌜∀ m ∈ o.2.val, Ready m⌝⦄ := by
  have one := fun e (k : ∀ o, e.authz = some o → Parsed o) => imported_spec decoded modest e rs a k fair
  have walk := loop_partial
    (body := fun (x : alloc.vec.Vec descriptor.Method × Std.Usize) =>
      descriptor.register.resolve_imports_loop.body s es rs a x.1 x.2)
    (fun x => ∀ m ∈ x.1.val, Ready m) (fun o => ∀ m ∈ o.2.val, Ready m)
    (by
      rintro ⟨ms, i⟩ ok
      dsimp only at ok ⊢
      unfold descriptor.register.resolve_imports_loop.body
      returned [one] <;> grind [Entry])
  unfold descriptor.register.resolve_imports descriptor.register.resolve_imports_loop
  returned [walk] <;> grind
end

/-! ## Copies -/

theorem field_same (f : wire.Field) : wire.Field.Insts.CoreCloneClone.clone f = .ok f := by
  obtain ⟨n, v⟩ := f
  have copy : ∀ v : alloc.vec.Vec Std.U8, alloc.vec.CloneVec.clone core.clone.CloneU8 v = .ok v :=
    fun _ => alloc.vec.CloneVec.clone_eq_self_iff.mpr (by intros; rfl)
  cases v <;> first | rfl | skip
  simp [wire.Field.Insts.CoreCloneClone.clone, wire.Value.Insts.CoreCloneClone.clone, copy, Aeneas.Bounded.lift,
    core.clone.impls.CloneU32.clone]

theorem record_same (r : descriptor.record.Record) : descriptor.record.Record.Insts.CoreCloneClone.clone r = .ok r := by
  unfold descriptor.record.Record.Insts.CoreCloneClone.clone
  rw [alloc.vec.CloneVec.clone_eq_self_iff.mpr fun f _ => field_same f]; rfl

theorem entry_same (e : descriptor.register.ImportedEntry) :
    descriptor.register.ImportedEntry.Insts.CoreCloneClone.clone e = .ok e := by
  obtain ⟨n, a, x, y⟩ := e
  unfold descriptor.register.ImportedEntry.Insts.CoreCloneClone.clone
  rw [AuthzProof.textClone]
  cases a with
  | none => rfl
  | some r =>
    simp only [core.option.Option.clone, record_same]; rfl

theorem options_same (o : descriptor.register.ServiceOptions) :
    descriptor.register.ServiceOptions.Insts.CoreCloneClone.clone o = .ok o := by
  obtain ⟨n, a, x⟩ := o
  unfold descriptor.register.ServiceOptions.Insts.CoreCloneClone.clone
  rw [AuthzProof.textClone, bind_ok, alloc.vec.CloneVec.clone_eq_self_iff.mpr fun f _ => entry_same f]; rfl

/-- What every element keeps when copied, the copied list keeps. -/
theorem vec_kept {α : Type} {i : core.clone.Clone α} {P : α → Prop} (keep : ∀ x y, P x → i.clone x = .ok y → P y)
    {v w : alloc.vec.Vec α} (e : alloc.vec.CloneVec.clone i v = .ok w) (h : ∀ x ∈ v.val, P x) : ∀ x ∈ w.val, P x := by
  have all : ∀ (l l' : List α), alloc.vec.cloneElements i l = .ok l' → (∀ x ∈ l, P x) → ∀ x ∈ l', P x := by
    intro l
    induction l with
    | nil => intro l' e _; cases e; simp
    | cons a t ih =>
      intro l' e h
      unfold alloc.vec.cloneElements at e
      obtain ⟨a', ea, e⟩ := passed e
      obtain ⟨t', et, e⟩ := passed e
      cases e
      intro x m
      rcases List.mem_cons.mp m with rfl | m
      · exact keep _ _ (h a (by simp)) ea
      · exact ih t' et (fun x m => h x (by simp [m])) x m
  unfold alloc.vec.CloneVec.clone at e
  split at e
  · cases e; exact all _ _ ‹_› h
  · cases e
  · cases e

/-! ## Resources -/

/-- A resource as read from a descriptor: every text fits, and so do its service name and patterns. -/
structure Good (r : descriptor.Resource) : Prop where
  fair : Fair r
  service : r.service.val.length ≤ 253
  patterns : Brief r.patterns

theorem good_service {r : descriptor.Resource} (h : Good r) : r.service.val.length ≤ 253 := h.service
grind_pattern good_service => r.service

theorem read_optional_good (m o b) (small : Small o) : ⦃⌜True⌝⦄ descriptor.geometry.Resource.read_optional m o b
    ⦃⇓? r => ⌜∀ x, r = .Ok x → Good x⌝⦄ :=
  partial_iff.mpr fun _ _ e x same => ⟨of_ok (read_optional_spec m o b small) trivial e x same,
    CatalogSize.resource_service_bound (same ▸ e), of_ok (patterns_spec m o b) trivial e x same⟩

theorem read_good (m o) (small : Small o) : ⦃⌜True⌝⦄ descriptor.geometry.Resource.read m o
    ⦃⇓? r => ⌜∀ x, r = .Ok x → Good x⌝⦄ := read_optional_good m o true small

theorem atom_same (a : domain.Atom) : domain.Atom.Insts.CoreCloneClone.clone a = .ok a := by
  cases a <;> simp [domain.Atom.Insts.CoreCloneClone.clone, AuthzProof.textClone]

theorem pattern_same (a : domain.Pattern) : domain.Pattern.Insts.CoreCloneClone.clone a = .ok a := by
  unfold domain.Pattern.Insts.CoreCloneClone.clone
  rw [alloc.vec.CloneVec.clone_eq_self_iff.mpr fun x _ => atom_same x]; rfl

theorem resource_same (r : descriptor.Resource) : descriptor.Resource.Insts.CoreCloneClone.clone r = .ok r := by
  unfold descriptor.Resource.Insts.CoreCloneClone.clone
  simp only [AuthzProof.textClone, bind_ok]
  rw [alloc.vec.CloneVec.clone_eq_self_iff.mpr fun x _ => pattern_same x]; rfl

theorem good_clone (r : descriptor.Resource) (good : Good r) :
    ⦃⌜True⌝⦄ descriptor.Resource.Insts.CoreCloneClone.clone r ⦃⇓? x => ⌜Good x⌝⦄ :=
  partial_iff.mpr fun _ _ e => by rw [resource_same] at e; cases e; exact good

theorem good_to_vec (rs : Slice descriptor.Resource) (good : ∀ r ∈ rs.val, Good r) :
    ⦃⌜True⌝⦄ alloc.slice.Slice.to_vec descriptor.Resource.Insts.CoreCloneClone rs ⦃⇓? x => ⌜∀ r ∈ x.val, Good r⌝⦄ :=
  partial_iff.mpr fun _ _ e => vec_kept (fun x _ h k => of_ok (good_clone x h) trivial k) e good

attribute [local spec] read_good read_optional_good good_clone good_to_vec

theorem local_resources_spec (s : descriptor.schema.Schema) (p) :
    ⦃⌜True⌝⦄ descriptor.register.Schema.local_resources s p
    ⦃⇓? o => ⌜∀ rs, o = .Ok rs → ∀ r ∈ rs.val, Good r⌝⦄ := by
  have walk := loop_partial
    (body := fun (x : core.slice.iter.Iter descriptor.schema.Message × alloc.vec.Vec descriptor.Resource) =>
      descriptor.register.Schema.local_resources_loop.body s.files s.messages s.enums s.services s.extensions p x.1 x.2)
    (fun x => ∀ r ∈ x.2.val, Good r) (fun o => ∀ rs, o = .Ok rs → ∀ r ∈ rs.val, Good r)
    (by
      rintro ⟨iter, rs⟩ ok
      dsimp only at ok ⊢
      unfold descriptor.register.Schema.local_resources_loop.body
      returned <;> grind)
  unfold descriptor.register.Schema.local_resources descriptor.register.Schema.local_resources_loop
  returned [walk] <;> grind

theorem message_resources_spec (s : descriptor.schema.Schema) (rs : alloc.vec.Vec descriptor.Resource)
    (good : ∀ r ∈ rs.val, Good r) : ⦃⌜True⌝⦄ descriptor.register.Schema.add_message_resources s rs
    ⦃⇓? o => ⌜∀ r ∈ o.2.val, Good r⌝⦄ := by
  have walk := loop_partial
    (body := fun (x : core.slice.iter.Iter descriptor.schema.Message × alloc.vec.Vec descriptor.Resource) =>
      descriptor.register.Schema.add_message_resources_loop.body s.files s.messages s.enums s.services s.extensions x.1 x.2)
    (fun x => ∀ r ∈ x.2.val, Good r) (fun o => ∀ r ∈ o.2.val, Good r)
    (by
      rintro ⟨iter, rs⟩ ok
      dsimp only at ok ⊢
      unfold descriptor.register.Schema.add_message_resources_loop.body
      returned <;> grind)
  unfold descriptor.register.Schema.add_message_resources descriptor.register.Schema.add_message_resources_loop
  returned [walk] <;> grind

theorem file_records_spec (fs : Slice wire.Field) : ⦃⌜True⌝⦄ descriptor.register.parse_file_resource_records fs
    ⦃⇓? o => ⌜∀ rs, o = .Ok rs → ∀ r ∈ rs.val, Parsed r⌝⦄ := by
  have walk := loop_partial
    (body := fun (x : core.slice.iter.Iter wire.Field × alloc.vec.Vec descriptor.record.Record) =>
      descriptor.register.parse_file_resource_records_loop.body x.1 x.2)
    (fun x => ∀ r ∈ x.2.val, Parsed r) (fun o => ∀ rs, o = .Ok rs → ∀ r ∈ rs.val, Parsed r)
    (by
      rintro ⟨iter, rs⟩ ok
      dsimp only at ok ⊢
      unfold descriptor.register.parse_file_resource_records_loop.body
      returned [parse_spec] <;> grind)
  unfold descriptor.register.parse_file_resource_records descriptor.register.parse_file_resource_records_loop
  returned [walk] <;> grind

attribute [local spec] file_records_spec

theorem file_definitions_spec (s : descriptor.schema.Schema) (i) :
    ⦃⌜True⌝⦄ descriptor.register.Schema.file_resource_definitions s i
    ⦃⇓? o => ⌜∀ rs, o = .Ok rs → ∀ r ∈ rs.val, Parsed r⌝⦄ := by
  unfold descriptor.register.Schema.file_resource_definitions
  returned <;> grind

attribute [local spec] file_definitions_spec

theorem file_resources_at_spec (s : descriptor.schema.Schema) (i) (rs : alloc.vec.Vec descriptor.Resource)
    (good : ∀ r ∈ rs.val, Good r) : ⦃⌜True⌝⦄ descriptor.register.Schema.add_file_resources_at s i rs
    ⦃⇓? o => ⌜∀ r ∈ o.2.val, Good r⌝⦄ := by
  have walk : ∀ iter t, (∀ o ∈ iter.remaining, Parsed o) →
      ⦃⌜True⌝⦄ descriptor.register.Schema.add_file_resources_at_loop iter rs t ⦃⇓? o => ⌜∀ r ∈ o.val, Good r⌝⦄ :=
    fun iter t ok => loop_partial
      (body := fun (x : core.slice.iter.Iter descriptor.record.Record × alloc.vec.Vec descriptor.Resource) =>
        descriptor.register.Schema.add_file_resources_at_loop.body t x.1 x.2)
      (fun x => (∀ o ∈ x.1.remaining, Parsed o) ∧ ∀ r ∈ x.2.val, Good r) (fun o => ∀ r ∈ o.val, Good r)
      (by
        rintro ⟨iter, rs⟩ ⟨os, ok⟩
        dsimp only at os ok ⊢
        unfold descriptor.register.Schema.add_file_resources_at_loop.body
        returned <;> grind) _ ⟨ok, good⟩
  unfold descriptor.register.Schema.add_file_resources_at
  returned [walk] <;> grind

theorem file_resources_spec (s : descriptor.schema.Schema) (rs : alloc.vec.Vec descriptor.Resource)
    (good : ∀ r ∈ rs.val, Good r) : ⦃⌜True⌝⦄ descriptor.register.Schema.add_file_resources s rs
    ⦃⇓? o => ⌜∀ r ∈ o.2.val, Good r⌝⦄ := by
  have walk := loop_partial
    (body := fun (x : alloc.vec.Vec descriptor.Resource × Std.Usize) =>
      descriptor.register.Schema.add_file_resources_loop.body s x.1 x.2)
    (fun x => ∀ r ∈ x.1.val, Good r) (fun o => ∀ r ∈ o.2.val, Good r)
    (by
      rintro ⟨rs, i⟩ ok
      dsimp only at ok ⊢
      unfold descriptor.register.Schema.add_file_resources_loop.body
      returned [file_resources_at_spec] <;> grind)
  unfold descriptor.register.Schema.add_file_resources descriptor.register.Schema.add_file_resources_loop
  returned [walk] <;> grind

attribute [local spec] local_resources_spec message_resources_spec file_resources_spec

theorem available_spec (s : descriptor.schema.Schema) (rs : Slice descriptor.Resource)
    (good : ∀ r ∈ rs.val, Good r) : ⦃⌜True⌝⦄ descriptor.register.Schema.available_resources s rs
    ⦃⇓? o => ⌜∀ ws, o = .Ok ws → ∀ r ∈ ws.val, Good r⌝⦄ := by
  have walk := loop_partial
    (body := fun (x : core.slice.iter.Iter descriptor.Resource × alloc.vec.Vec descriptor.Resource) =>
      descriptor.register.Schema.available_resources_loop.body x.1 x.2)
    (fun x => (∀ r ∈ x.1.remaining, Good r) ∧ ∀ r ∈ x.2.val, Good r) (fun o => ∀ r ∈ o.val, Good r)
    (by
      rintro ⟨iter, rs⟩ ⟨os, ok⟩
      dsimp only at os ok ⊢
      unfold descriptor.register.Schema.available_resources_loop.body
      returned <;> grind)
  unfold descriptor.register.Schema.available_resources descriptor.register.Schema.available_resources_loop
  returned [walk] <;> grind

/-! ## Service options and names -/

theorem options_spec (s : descriptor.schema.Schema) (v) : ⦃⌜True⌝⦄ descriptor.register.Schema.service_options s v
    ⦃⇓? o => ⌜∀ x, o = .Ok x → ∀ e ∈ x.imported.val, Entry e⌝⦄ := by
  have walk : ∀ (iter : core.slice.iter.Iter _) (value), Parsed value → (∀ o ∈ iter.remaining, Parsed o) → ⦃⌜True⌝⦄ descriptor.register.Schema.service_options_loop0 iter value (alloc.vec.Vec.new _)
      ⦃⇓? o => ⌜∀ x, o = .Ok x → ∀ e ∈ x.imported.val, Entry e⌝⦄ := fun iter value parsed all => loop_partial
    (body := fun (x : core.slice.iter.Iter descriptor.record.Record × alloc.vec.Vec descriptor.register.ImportedEntry) =>
      descriptor.register.Schema.service_options_loop0.body value x.1 x.2)
    (fun x => (∀ o ∈ x.1.remaining, Parsed o) ∧ ∀ e ∈ x.2.val, Entry e) (fun o => ∀ x, o = .Ok x → ∀ e ∈ x.imported.val, Entry e)
    (by
      rintro ⟨iter, es⟩ ⟨os, ok⟩
      dsimp only at os ok ⊢
      unfold descriptor.register.Schema.service_options_loop0.body
      returned <;> grind [Entry]) _ ⟨all, by simp [alloc.vec.Vec.new]⟩
  unfold descriptor.register.Schema.service_options
  returned [walk] <;> grind

theorem prefix_spec (rs : Slice descriptor.Resource) (good : ∀ r ∈ rs.val, Good r) :
    ⦃⌜True⌝⦄ descriptor.register.service_prefix rs ⦃⇓? o => ⌜∀ t, o = some t → t.val.length ≤ 253⌝⦄ := by
  have walk := loop_partial
    (body := fun (x : core.slice.iter.Iter descriptor.Resource × Option name.Text) =>
      descriptor.register.service_prefix_loop.body x.1 x.2)
    (fun x => (∀ r ∈ x.1.remaining, Good r) ∧ ∀ t, x.2 = some t → t.val.length ≤ 253)
    (fun o => ∀ t, o = some t → t.val.length ≤ 253)
    (by
      rintro ⟨iter, p⟩ ⟨os, ok⟩
      dsimp only at os ok ⊢
      unfold descriptor.register.service_prefix_loop.body
      returned <;> grind)
  unfold descriptor.register.service_prefix descriptor.register.service_prefix_loop
  returned [walk] <;> grind

theorem service_name_spec (t : name.Text) : ⦃⌜True⌝⦄ descriptor.geometry.service_name t
    ⦃⇓? b => ⌜b = true → t.val.length ≤ 253⌝⦄ :=
  partial_iff.mpr fun _ _ e same => CatalogSize.service_name_true_length (same ▸ e)

attribute [local spec] options_spec prefix_spec service_name_spec

theorem api_spec (rs : Slice descriptor.Resource) (t) (good : ∀ r ∈ rs.val, Good r) :
    ⦃⌜True⌝⦄ descriptor.register.api_name rs t
    ⦃⇓? o => ⌜∀ n, o = .Ok (some n) → n.val.length ≤ 253⌝⦄ := by
  unfold descriptor.register.api_name
  returned <;> grind

attribute [local spec] api_spec

/-! ## Members -/

/-- A member service with its options and the resources of its package. -/
abbrev Member := Std.Usize × descriptor.register.ServiceOptions × name.Text × alloc.vec.Vec descriptor.Resource

def Sound (m : Member) : Prop := (∀ e ∈ m.2.1.imported.val, Entry e) ∧ ∀ r ∈ m.2.2.2.val, Good r

theorem options_clone_spec (o : descriptor.register.ServiceOptions) :
    ⦃⌜True⌝⦄ descriptor.register.ServiceOptions.Insts.CoreCloneClone.clone o ⦃⇓? x => ⌜x = o⌝⦄ :=
  partial_iff.mpr fun _ _ e => by rw [options_same] at e; cases e; rfl

attribute [local spec] options_clone_spec

theorem sibling_spec (s : descriptor.schema.Schema) (i p) (rs : Slice descriptor.Resource) (t)
    (ms : alloc.vec.Vec Member) (good : ∀ r ∈ rs.val, Good r) (sound : ∀ m ∈ ms.val, Sound m) :
    ⦃⌜True⌝⦄ descriptor.register.push_sibling_member s i p rs t ms ⦃⇓? o => ⌜∀ m ∈ o.2.val, Sound m⌝⦄ := by
  unfold descriptor.register.push_sibling_member
  returned <;> grind [Sound]

theorem members_spec (s : descriptor.schema.Schema) (i) (o : descriptor.register.ServiceOptions) (p)
    (rs : Slice descriptor.Resource) (l) (good : ∀ r ∈ rs.val, Good r) (entries : ∀ e ∈ o.imported.val, Entry e) :
    ⦃⌜True⌝⦄ descriptor.register.collect_members s i o p rs l
    ⦃⇓? o => ⌜∀ ms, o = .Ok ms → ∀ m ∈ ms.val, Sound m⌝⦄ := by
  have walk : ∀ t (ms : alloc.vec.Vec Member) j, (∀ m ∈ ms.val, Sound m) →
      ⦃⌜True⌝⦄ descriptor.register.collect_members_loop s i p rs t ms j
      ⦃⇓? o => ⌜∀ ms, o = .Ok ms → ∀ m ∈ ms.val, Sound m⌝⦄ := fun t ms j ok => loop_partial
    (body := fun (x : alloc.vec.Vec Member × Std.Usize) =>
      descriptor.register.collect_members_loop.body s i p rs t x.1 x.2)
    (fun x => ∀ m ∈ x.1.val, Sound m) (fun o => ∀ ms, o = .Ok ms → ∀ m ∈ ms.val, Sound m)
    (by
      rintro ⟨ms, j⟩ ok
      dsimp only at ok ⊢
      unfold descriptor.register.collect_members_loop.body
      returned [sibling_spec] <;> grind) _ ok
  unfold descriptor.register.collect_members
  returned [walk] <;> grind [Sound]

theorem member_resources_spec (m : Member) (rs : alloc.vec.Vec descriptor.Resource) (sound : Sound m)
    (good : ∀ r ∈ rs.val, Good r) :
    ⦃⌜True⌝⦄ descriptor.register.add_member_resources m rs ⦃⇓? o => ⌜∀ r ∈ o.2.val, Good r⌝⦄ := by
  obtain ⟨i, o, p, v⟩ := m
  have all : ∀ r ∈ v.val, Good r := sound.2
  have walk := loop_partial
    (body := fun (x : alloc.vec.Vec descriptor.Resource × Std.Usize) =>
      descriptor.register.add_member_resources_loop.body (i, o, p, v) x.1 x.2)
    (fun x => ∀ r ∈ x.1.val, Good r) (fun o => ∀ r ∈ o.2.val, Good r)
    (by
      rintro ⟨rs, j⟩ ok
      dsimp only at ok ⊢
      unfold descriptor.register.add_member_resources_loop.body
      returned <;> grind)
  unfold descriptor.register.add_member_resources descriptor.register.add_member_resources_loop
  returned [walk] <;> grind

theorem combine_spec (ms : Slice Member) (sound : ∀ m ∈ ms.val, Sound m) :
    ⦃⌜True⌝⦄ descriptor.register.combine_resources ms
    ⦃⇓? o => ⌜∀ rs, o = .Ok rs → ∀ r ∈ rs.val, Good r⌝⦄ := by
  have walk := loop_partial
    (body := fun (x : alloc.vec.Vec descriptor.Resource × alloc.vec.Vec name.Text × Std.Usize) =>
      descriptor.register.combine_resources_loop.body ms x.1 x.2.1 x.2.2)
    (fun x => ∀ r ∈ x.1.val, Good r) (fun o => ∀ rs, o = .Ok rs → ∀ r ∈ rs.val, Good r)
    (by
      rintro ⟨rs, ps, j⟩ ok
      dsimp only at ok ⊢
      unfold descriptor.register.combine_resources_loop.body
      returned [member_resources_spec] <;> grind)
  unfold descriptor.register.combine_resources descriptor.register.combine_resources_loop
  returned [walk] <;> grind

theorem entry_clone_spec (o : descriptor.register.ImportedEntry) :
    ⦃⌜True⌝⦄ descriptor.register.ImportedEntry.Insts.CoreCloneClone.clone o ⦃⇓? x => ⌜x = o⌝⦄ :=
  partial_iff.mpr fun _ _ e => by rw [entry_same] at e; cases e; rfl

theorem merge_spec (es : alloc.vec.Vec descriptor.register.ImportedEntry) (e) (entries : ∀ e ∈ es.val, Entry e)
    (one : Entry e) : ⦃⌜True⌝⦄ descriptor.register.merge_service_import es e
    ⦃⇓? o => ⌜∀ e ∈ o.2.val, Entry e⌝⦄ := by
  unfold descriptor.register.merge_service_import
  returned [entry_clone_spec] <;> grind

theorem service_imports_spec (xs : Slice descriptor.register.ImportedEntry)
    (es : alloc.vec.Vec descriptor.register.ImportedEntry) (more : ∀ e ∈ xs.val, Entry e) (entries : ∀ e ∈ es.val, Entry e) :
    ⦃⌜True⌝⦄ descriptor.register.add_service_imports xs es ⦃⇓? o => ⌜∀ e ∈ o.2.val, Entry e⌝⦄ := by
  have walk := loop_partial
    (body := fun (x : alloc.vec.Vec descriptor.register.ImportedEntry × Std.Usize) =>
      descriptor.register.add_service_imports_loop.body xs x.1 x.2)
    (fun x => ∀ e ∈ x.1.val, Entry e) (fun o => ∀ e ∈ o.2.val, Entry e)
    (by
      rintro ⟨rs, j⟩ ok
      dsimp only at ok ⊢
      unfold descriptor.register.add_service_imports_loop.body
      returned [merge_spec] <;> grind)
  unfold descriptor.register.add_service_imports descriptor.register.add_service_imports_loop
  returned [walk] <;> grind

theorem good_fair {rs : Slice descriptor.Resource} (good : ∀ r ∈ rs.val, Good r) : ∀ r ∈ rs.val, Fair r :=
  fun r m => (good r m).fair

section
variable (decoded : descriptor.schema.Schema.decode bytes = .ok (.Ok s)) (modest : Modest s)
include decoded modest

theorem local_methods_spec (ms : Slice Member) (rs ws : Slice descriptor.Resource) (a)
    (sound : ∀ m ∈ ms.val, Sound m) (good : ∀ r ∈ rs.val, Good r) (good' : ∀ r ∈ ws.val, Good r) :
    ⦃⌜True⌝⦄ descriptor.register.collect_local_methods s ms rs ws a (alloc.vec.Vec.new _) (alloc.vec.Vec.new _)
    ⦃⇓? o => ⌜(∀ m ∈ o.2.1.val, Ready m) ∧ ∀ e ∈ o.2.2.val, Entry e⌝⦄ := by
  have one := fun v b ms => service_methods_spec decoded modest v b rs ws a ms (good_fair good) (good_fair good')
  have walk := loop_partial
    (body := fun (x : alloc.vec.Vec descriptor.Method × alloc.vec.Vec descriptor.register.ImportedEntry × Bool × Std.Usize) =>
      descriptor.register.collect_local_methods_loop.body s ms rs ws a x.1 x.2.1 x.2.2.1 x.2.2.2)
    (fun x => (∀ m ∈ x.1.val, Ready m) ∧ ∀ e ∈ x.2.1.val, Entry e)
    (fun o => (∀ m ∈ o.2.1.val, Ready m) ∧ ∀ e ∈ o.2.2.val, Entry e)
    (by
      rintro ⟨os, es, b, j⟩ ⟨ok, en⟩
      dsimp only at ok en ⊢
      unfold descriptor.register.collect_local_methods_loop.body
      returned [one, service_imports_spec] <;> grind [Sound])
  unfold descriptor.register.collect_local_methods descriptor.register.collect_local_methods_loop
  returned [walk] <;> grind
end

/-! ## Interpretation -/

theorem options_fact {s v o} (e : descriptor.register.Schema.service_options s v = .ok (.Ok o)) :
    ∀ e ∈ o.imported.val, Entry e := of_ok (options_spec s v) trivial e _ rfl
theorem local_fact {s p rs} (e : descriptor.register.Schema.local_resources s p = .ok (.Ok rs)) :
    ∀ r ∈ rs.val, Good r := of_ok (local_resources_spec s p) trivial e _ rfl
theorem api_fact {rs t n} (e : descriptor.register.api_name rs t = .ok (.Ok n)) (good : ∀ r ∈ rs.val, Good r) :
    ∀ x, n = some x → x.val.length ≤ 253 := by
  rintro x rfl; exact of_ok (api_spec rs t good) trivial e x rfl
theorem members_fact {s i o p rs l ms} (e : descriptor.register.collect_members s i o p rs l = .ok (.Ok ms))
    (good : ∀ r ∈ rs.val, Good r) (entries : ∀ e ∈ o.imported.val, Entry e) : ∀ m ∈ ms.val, Sound m :=
  of_ok (members_spec s i o p rs l good entries) trivial e _ rfl
theorem combine_fact {ms rs} (e : descriptor.register.combine_resources ms = .ok (.Ok rs))
    (sound : ∀ m ∈ ms.val, Sound m) : ∀ r ∈ rs.val, Good r := of_ok (combine_spec ms sound) trivial e _ rfl
theorem available_fact {s rs ws} (e : descriptor.register.Schema.available_resources s rs = .ok (.Ok ws))
    (good : ∀ r ∈ rs.val, Good r) : ∀ r ∈ ws.val, Good r := of_ok (available_spec s rs good) trivial e _ rfl

theorem modest_fact (decoded : descriptor.schema.Schema.decode bytes = .ok (.Ok s)) : Modest s :=
  of_ok (DescriptorSize.decode_spec bytes) trivial decoded _ rfl

theorem methods_fact {ms rs ws a o os es} (decoded : descriptor.schema.Schema.decode bytes = .ok (.Ok s))
    (e : descriptor.register.collect_local_methods s ms rs ws a (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) =
      .ok (o, os, es)) (sound : ∀ m ∈ ms.val, Sound m) (good : ∀ r ∈ rs.val, Good r) (good' : ∀ r ∈ ws.val, Good r) :
    (∀ m ∈ os.val, Ready m) ∧ ∀ e ∈ es.val, Entry e :=
  of_ok (local_methods_spec decoded (modest_fact decoded) ms rs ws a sound good good') trivial e

theorem imports_fact {es rs a ms o os} (decoded : descriptor.schema.Schema.decode bytes = .ok (.Ok s))
    (e : descriptor.register.resolve_imports s es rs a ms = .ok (o, os)) (entries : ∀ e ∈ es.val, Entry e)
    (good : ∀ r ∈ rs.val, Good r) (ready : ∀ m ∈ ms.val, Ready m) : ∀ m ∈ os.val, Ready m :=
  of_ok (imports_spec decoded (modest_fact decoded) es rs a ms entries (good_fair good) ready) trivial e

set_option maxHeartbeats 4000000 in
/-- Every method of an interpreted catalog is ready for binding, its service name is bounded, and its
    resources are as read. -/
theorem interpret_ready {service : Str} {c : descriptor.Catalog}
    (interpreted : descriptor.register.Catalog.interpret bytes service = .ok (.Ok c)) :
    (∀ m ∈ c.methods.val, Ready m) ∧ Authoring.ServiceBound c ∧ ∀ r ∈ c.resources.val, Good r := by
  have h := interpreted
  unfold descriptor.register.Catalog.interpret at h
  follow h
  all_goals first | exact trivial | (cases h; done) | skip
  all_goals cases h
  all_goals
    unfold Authoring.ServiceBound
    grind [→ branch_continue, → options_fact, → local_fact, → api_fact, → members_fact, → combine_fact,
      → available_fact, → methods_fact, → imports_fact]
end AuthzProof.CatalogReady

