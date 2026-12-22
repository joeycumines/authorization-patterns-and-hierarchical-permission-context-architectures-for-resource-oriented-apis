module
public import AuthzProof.Prefix
public import AuthzProof.Scan

/-! Exact first-match lookups, even before symbol uniqueness has been
    established. A caller cannot replace a missing method with a suffix or
    an unqualified protobuf name. -/
public section
open Aeneas.Bounded authz authz.descriptor
namespace AuthzProof.Lookup

theorem equal (a b : Str) :
    alloc.string.String.eq a b = .ok (decide (a = b)) :=
  textEquality a b

theorem catalog_views (c : Catalog) :
    Catalog.api_service c = .ok c.service ∧ Catalog.impl.methods c = .ok c.methods ∧
      Catalog.impl.keys c = .ok c.keys := by
  refine ⟨?_,rfl,rfl⟩
  unfold Catalog.api_service
  cases c.service <;> rfl

theorem rpc (c : Catalog) (path : Str) :
    ∃ result, Catalog.method c path = .ok result ∧
      Scan.Lookup (fun m => m.rpc = path) c.methods.val result := by
  apply Scan.lookup (Catalog.method_loop.body path) _ rfl _ _ c.methods.val
  all_goals
    intro method rest eq
    simp [Catalog.method_loop.body, show alloc.string.String.eq_str = alloc.string.String.eq from rfl, equal, eq]

theorem method_iff (c : Catalog) (path : Str) (result : Option Method) :
    Catalog.method c path = .ok result ↔
      Scan.Lookup (fun m => m.rpc = path) c.methods.val result := by
  obtain ⟨found, eq, spec⟩ := rpc c path
  rw [eq, Result.ok.injEq]
  exact ⟨fun h => h ▸ spec, spec.unique⟩

theorem key (c : Catalog) (tag : Str) :
    ∃ result, Catalog.key c tag = .ok result ∧
      Scan.Lookup (fun k => k.permission.key = tag) c.keys.val result := by
  apply Scan.lookup (Catalog.key_loop.body tag) _ rfl _ _ c.keys.val
  all_goals
    intro item rest eq
    simp [Catalog.key_loop.body, show alloc.string.String.eq_str = alloc.string.String.eq from rfl, equal, eq]

theorem message (s : schema.Schema) (id : Str) :
    ∃ result, s.message id = .ok result ∧
      Scan.Lookup (fun m => m.name = id) s.messages.val result := by
  apply Scan.lookup (schema.Schema.message_loop.body id) _ rfl _ _ s.messages.val
  all_goals
    intro item rest eq
    simp [schema.Schema.message_loop.body, equal, eq]

theorem file (s : schema.Schema) (id : Str) :
    ∃ result, s.file id = .ok result ∧
      Scan.Lookup (fun f => f.name = id) s.files.val result := by
  apply Scan.lookup (schema.Schema.file_loop.body id) _ rfl _ _ s.files.val
  all_goals
    intro item rest eq
    simp [schema.Schema.file_loop.body, equal, eq]

theorem service (s : schema.Schema) (id : Str) :
    ∃ result, s.service id = .ok result ∧
      Scan.Lookup (fun svc => svc.name = id) s.services.val result := by
  apply Scan.lookup (schema.Schema.service_loop.body id) _ rfl _ _ s.services.val
  all_goals
    intro item rest eq
    simp [schema.Schema.service_loop.body, equal, eq]

theorem enumeration (s : schema.Schema) (id : Str) :
    ∃ result, s.enumeration id = .ok result ∧
      Scan.Lookup (fun e => e.name = id) s.enums.val result := by
  apply Scan.lookup (schema.Schema.enumeration_loop.body id) _ rfl _ _ s.enums.val
  all_goals
    intro item rest eq
    simp [schema.Schema.enumeration_loop.body, equal, eq]

theorem named (m : schema.Message) (id : Slice Std.U8) :
    ∃ result, m.named id = .ok result ∧
      Scan.Lookup (fun f => f.name.bytes.val = id.val) m.fields.val result := by
  apply Scan.lookup (schema.Message.named_loop.body id) _ rfl _ _ m.fields.val
  all_goals
    intro item rest eq
    simp [schema.Message.named_loop.body, textAsBytes, equalBytes, eq]

theorem field (m : schema.Message) (number : Std.U32) :
    ∃ result, m.field number = .ok result ∧
      Scan.Lookup (fun f => f.number = number) m.fields.val result := by
  apply Scan.lookup (schema.Message.field_loop.body number) _ rfl _ _ m.fields.val
  all_goals
    intro item rest eq
    simp [schema.Message.field_loop.body, eq]

theorem role (p : policy.document.Policy) (id : Str) :
    ∃ result, policy.expand.Policy.role p id = .ok result ∧
      Scan.Lookup (fun r => r.name = id) p.roles.val result := by
  apply Scan.lookup (policy.expand.Policy.role_loop.body id) _ rfl _ _ p.roles.val
  all_goals
    intro item rest eq
    simp [policy.expand.Policy.role_loop.body, equal, eq]

end AuthzProof.Lookup
