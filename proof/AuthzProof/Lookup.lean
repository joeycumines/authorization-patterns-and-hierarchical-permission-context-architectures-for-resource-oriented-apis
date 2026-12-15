module
public import AuthzProof.Prefix
public import AuthzProof.Scan

/-! Exact first-match lookups, even before symbol uniqueness has been
    established. A caller cannot replace a missing method with a suffix or
    an unqualified protobuf name. -/
public section
open Aeneas.Bounded authz authz.descriptor
namespace AuthzProof.Lookup

theorem equal (a b : name.Text) :
    name.Text.Insts.CoreCmpPartialEqText.eq a b = .ok (decide (a = b)) :=
  textEquality a b

theorem catalog_views (c : Catalog) :
    Catalog.impl.service c = .ok c.service ∧ Catalog.impl.methods c = .ok c.methods ∧
      Catalog.impl.keys c = .ok c.keys := ⟨rfl, rfl, rfl⟩

theorem rpc (c : Catalog) (path : Slice Std.U8) :
    ∃ result, Catalog.lookup c path = .ok result ∧
      Scan.Lookup (fun m => m.rpc.val = path.val) c.methods.val result := by
  apply Scan.lookup (Catalog.lookup_loop.body path) _ rfl _ _ c.methods.val
  all_goals
    intro method rest eq
    simp [Catalog.lookup_loop.body, textIs, eq]

theorem method_iff (c : Catalog) (path : Str) (result : Option Method) :
    Catalog.method c path = .ok result ↔
      Scan.Lookup (fun m => m.rpc.val = path.bytes.val) c.methods.val result := by
  obtain ⟨found, eq, spec⟩ := rpc c path.bytes
  change Catalog.lookup c path.bytes = .ok result ↔ _
  rw [eq, Result.ok.injEq]
  exact ⟨fun h => h ▸ spec, spec.unique⟩

theorem key (c : Catalog) (tag : Str) :
    ∃ result, Catalog.key c tag = .ok result ∧
      Scan.Lookup (fun k => k.permission.key.val = tag.bytes.val) c.keys.val result := by
  apply Scan.lookup (Catalog.key_loop.body tag) _ rfl _ _ c.keys.val
  all_goals
    intro item rest eq
    simp [Catalog.key_loop.body, textIs, eq]

theorem message (s : schema.Schema) (id : name.Text) :
    ∃ result, s.message id = .ok result ∧
      Scan.Lookup (fun m => m.name = id) s.messages.val result := by
  apply Scan.lookup (schema.Schema.message_loop.body id) _ rfl _ _ s.messages.val
  all_goals
    intro item rest eq
    simp [schema.Schema.message_loop.body, equal, eq]

theorem file (s : schema.Schema) (id : name.Text) :
    ∃ result, s.file id = .ok result ∧
      Scan.Lookup (fun f => f.name = id) s.files.val result := by
  apply Scan.lookup (schema.Schema.file_loop.body id) _ rfl _ _ s.files.val
  all_goals
    intro item rest eq
    simp [schema.Schema.file_loop.body, equal, eq]

theorem service (s : schema.Schema) (id : name.Text) :
    ∃ result, s.service id = .ok result ∧
      Scan.Lookup (fun svc => svc.name = id) s.services.val result := by
  apply Scan.lookup (schema.Schema.service_loop.body id) _ rfl _ _ s.services.val
  all_goals
    intro item rest eq
    simp [schema.Schema.service_loop.body, equal, eq]

theorem enumeration (s : schema.Schema) (id : name.Text) :
    ∃ result, s.enumeration id = .ok result ∧
      Scan.Lookup (fun e => e.name = id) s.enums.val result := by
  apply Scan.lookup (schema.Schema.enumeration_loop.body id) _ rfl _ _ s.enums.val
  all_goals
    intro item rest eq
    simp [schema.Schema.enumeration_loop.body, equal, eq]

theorem named (m : schema.Message) (id : Slice Std.U8) :
    ∃ result, m.named id = .ok result ∧
      Scan.Lookup (fun f => f.name.val = id.val) m.fields.val result := by
  apply Scan.lookup (schema.Message.named_loop.body id) _ rfl _ _ m.fields.val
  all_goals
    intro item rest eq
    simp [schema.Message.named_loop.body, textIs, eq]

theorem field (m : schema.Message) (number : Std.U32) :
    ∃ result, m.field number = .ok result ∧
      Scan.Lookup (fun f => f.number = number) m.fields.val result := by
  apply Scan.lookup (schema.Message.field_loop.body number) _ rfl _ _ m.fields.val
  all_goals
    intro item rest eq
    simp [schema.Message.field_loop.body, eq]

theorem role (p : store.Policy) (id : name.Text) :
    ∃ result, policy.expand.Policy.role p id = .ok result ∧
      Scan.Lookup (fun r => r.name = id) p.roles.val result := by
  apply Scan.lookup (policy.expand.Policy.role_loop.body id) _ rfl _ _ p.roles.val
  all_goals
    intro item rest eq
    simp [policy.expand.Policy.role_loop.body, equal, eq]

end AuthzProof.Lookup
