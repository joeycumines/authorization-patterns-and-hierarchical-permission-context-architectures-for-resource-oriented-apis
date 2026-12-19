module
public import AuthzProof.CatalogReady
public import AuthzProof.BindingTotal
public import AuthzProof.ServerCapacity

/-! What a successful interpretation gives the flow: bounds on the catalog, and
binding that returns and keeps every plan within them. -/

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.CatalogReady
open BindingParts (Ready Key)
open RequestAddress (Aliases)

/-- A ready method keeps within what the flow needs. -/
theorem ready_bound {m : descriptor.Method} (ready : Ready m) : ServerCapacity.MethodBound m := by
  refine ⟨fun r hr => (ready.requirements r hr).key, ?_⟩
  cases eq : m.writer with
  | none => trivial
  | some w =>
    intro ms hms x hx
    cases g : x.guard with
    | none => trivial
    | some p => exact (ready.writer w eq).keys p ⟨ms, hms, x, hx, g⟩

/-- **Bounds.** An interpreted catalog is bounded. -/
theorem interpret_bound {bytes : Slice Std.U8} {service : Str} {c : descriptor.Catalog}
    (interpreted : descriptor.register.Catalog.interpret bytes service = .ok (.Ok c)) : ServerCapacity.CatalogBound c :=
  have ⟨ready, named, _⟩ := interpret_ready interpreted
  ⟨named, fun m h => ready_bound (ready m h)⟩

/-- **Termination and bounds.** For every method of an interpreted catalog and every body, binding returns
    and any plan is bounded. -/
theorem interpret_binds {bytes : Slice Std.U8} {service : Str} {c : descriptor.Catalog}
    (interpreted : descriptor.register.Catalog.interpret bytes service = .ok (.Ok c))
    {m : descriptor.Method} (mem : m ∈ c.methods.val) (body : request.Body) (aliases : Slice alias.Alias)
    (known : Aliases aliases.val) :
    ∃ r, request.bind_with_aliases c.schema m body aliases = .ok r ∧
      ∀ p key, r = .Ok p → server.method_key m = .ok key → ServerCapacity.PlanBound p key :=
  have ready := (interpret_ready interpreted).1 m mem
  have ⟨r, eq, planned⟩ := Triple.total_iff.mp (BindingTotal.bind_with_aliases_spec c.schema m body aliases) ⟨ready, known⟩
  ⟨r, eq, fun p _ h k => (planned p h).bound ready k⟩
end AuthzProof.CatalogReady
