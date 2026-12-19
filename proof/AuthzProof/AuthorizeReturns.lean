module
public import AuthzProof.Registered
public import AuthzProof.ServerCapacity
public import AuthzProof.Rpc

/-! Authorization returns, from the bytes of the descriptor to the answer. -/

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.Registered
open ServerCapacity (CatalogBound)

/-- The method a lookup answers is one the catalog lists. -/
theorem lookup_mem {c : descriptor.Catalog} {rpc : name.Text} {m : descriptor.Method}
    (found : descriptor.Catalog.lookup c rpc = .ok (some m)) : m ∈ c.methods.val := by
  obtain ⟨o, eq, spec⟩ := Lookup.rpc c rpc
  cases eq.symm.trans found
  simp only [Scan.Lookup] at spec
  exact spec.mem

theorem key_room {c : descriptor.Catalog} (bound : CatalogBound c) {m : descriptor.Method} {key : name.Text}
    (mem : m ∈ c.methods.val) (keyed : server.method_key m = .ok key) : ServerComposition.KeyStatusCap key := by
  cases (ServerHelpers.method_key_exact m).symm.trans keyed
  exact ServerCapacity.key_status_cap_of_bound (ServerCapacity.methodKeySpec_bound m (bound.2 m mem))

/-- **Termination.** Interpret any descriptor and register any policy with it: every call by every
    caller is then answered, at every revision and with every list of aliases whose names the library
    could have built. The caller's grants fit in memory, as they must to be passed at all. -/
theorem authorize_returns {bytes : Slice Std.U8} {service : Str} {c : descriptor.Catalog}
    (interpreted : descriptor.register.Catalog.interpret bytes service = .ok (.Ok c))
    {p m h e srv} (registered : server.Server.register c p m h e = .ok (.Ok srv))
    (caller : server.Caller) (call : request.Call) (revision : Str) (aliases : Slice alias.Alias)
    (names : RequestAddress.Aliases aliases.val)
    (memory : Storage.Addressable 112 caller.grants.val.length) :
    ∃ r, server.Server.authorize_with_aliases srv caller call revision aliases = .ok r := by
  have same : srv.catalog = c := by
    have bound := (CatalogReady.interpret_bound interpreted).1
    rw [(Triple.of_ok (register_spec bound (interpret_patterns interpreted) p m h e) trivial registered srv rfl).1]
  have bind {method} (found : descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method)) :=
    CatalogReady.interpret_binds interpreted (lookup_mem (same ▸ found)) call.body aliases names
  obtain ⟨r, eq, _⟩ := ServerComposition.authorize_with_aliases_total srv caller call revision aliases
    (fun _ _ found keyed => key_room (same ▸ CatalogReady.interpret_bound interpreted) (lookup_mem found) keyed)
    (fun method key plan found keyed bound => by
      obtain ⟨r, eq, planned⟩ := bind found
      rw [same] at bound
      cases eq.symm.trans bound
      exact ServerCapacity.flowCap_of_planBound (planned plan key rfl keyed))
    (fun _ _ => grants_total interpreted registered caller memory)
    (fun method found => by
      obtain ⟨r, eq, _⟩ := bind found
      exact ⟨r, same ▸ eq⟩)
  exact ⟨r, eq⟩
end AuthzProof.Registered
