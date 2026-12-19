module
public import AuthzProof.Client
public import AuthzProof.Primitives

/-! Client advisory state entry points: alias equivalence, exact state
    updates for authoritative denial/refresh/consumed tickets, and concrete
    reductions on refresh/initialization. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.ClientLaws
open AuthzProof

theorem offer_uses_empty_aliases (c : client.Client) (call : request.Call)
    (ceiling : policy.Ceiling) (now : freshness.Timestamp) :
    client.Client.offer c call ceiling now =
      client.Client.offer_with_aliases c call ceiling now ⟨[], by decide⟩ := rfl

theorem note_authoritative_denial_exact (c : client.Client) (scope : Option name.Name) :
    client.Client.note_authoritative_denial c scope =
      .ok { c with pending := false, history := alloc.vec.Vec.new client.Frame } := rfl

theorem receive_consumed_exact (c : client.Client) (t : client.Ticket)
    (resp : context.Response) (now : freshness.Timestamp)
    (hconsumed : t.consumed = true) :
    client.Client.receive c t resp now =
      .ok (⟨false, false, client.RefreshAction.None, ⟨0, by decide⟩⟩, c) := by
  unfold client.Client.receive
  simp [hconsumed]

theorem refresh_catalog_none (c : client.Client) (catalog : descriptor.Catalog)
    (etag : name.Text) (h : c.loaded_etag = none) :
    client.Client.refresh_catalog c catalog etag =
      .ok { c with catalog := catalog, loaded_etag := some etag } := by
  unfold client.Client.refresh_catalog
  simp [h]

theorem refresh_catalog_loaded (c : client.Client) (catalog : descriptor.Catalog)
    (etag old : name.Text) (h : c.loaded_etag = some old) :
    client.Client.refresh_catalog c catalog etag =
      if old = etag then
        .ok { c with catalog := catalog, loaded_etag := some etag }
      else
        .ok { c with catalog := catalog, loaded_etag := some etag, history := alloc.vec.Vec.new client.Frame } := by
  unfold client.Client.refresh_catalog
  rw [h]
  have hne : core.cmp.PartialEq.ne.trait_default
      name.Text.Insts.CoreCmpPartialEqText old etag = .ok (!decide (old = etag)) := by
    unfold core.cmp.PartialEq.ne.trait_default
    have he := textEquality old etag
    simp only [he, bind_ok]
    cases decide (old = etag) <;> rfl
  simp only [hne, bind_ok]
  by_cases heq : old = etag
  · simp [heq]
  · simp [heq]

section
private def txt (bytes : List Nat) (fits : bytes.length < UScalarTy.Usize.size := by decide)
    (byteRange : ∀ x ∈ bytes, x < 256 := by decide) : name.Text :=
  (Str.ofBytes bytes fits byteRange).bytes

private def emptyCatalog : descriptor.Catalog :=
  ⟨none, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩,
    ⟨⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩⟩⟩

private def optBytes : Option name.Text → List Nat
  | none => [] | some t => t.val.map (fun b => b.val)

private theorem refresh_catalog_changed_reduce :
    (do
      let c ← client.Client.new emptyCatalog (txt [115, 49]) .Multi
      let c1 ← client.Client.refresh_catalog c emptyCatalog (txt [101])
      let c2 ← client.Client.refresh_catalog c1 emptyCatalog (txt [102])
      return (c1.history.val.length, c2.history.val.length, optBytes c2.loaded_etag)) =
    .ok (0, 0, [102]) := rfl

private theorem refresh_catalog_same_reduce :
    (do
      let c ← client.Client.new emptyCatalog (txt [115, 49]) .Multi
      let c1 ← client.Client.refresh_catalog c emptyCatalog (txt [101])
      let c2 ← client.Client.refresh_catalog c1 emptyCatalog (txt [101])
      return (c2.history.val.length, optBytes c2.loaded_etag)) =
    .ok (0, [101]) := rfl

private theorem consumed_ticket_reduce :
    (do
      let c ← client.Client.new emptyCatalog (txt [115, 49]) .Multi
      let resp : context.Response :=
        ⟨⟨txt [97], txt [98], txt [99], txt [100], ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩⟩,
         .GrantShaped, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨0, by decide⟩⟩
      let ticket : client.Ticket :=
        ⟨txt [97], txt [115, 49], ⟨[], by decide⟩, .GrantShaped, none, true⟩
      let (r, c1) ← client.Client.receive c ticket resp ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
      return (r.accepted, r.completed, c1.pending)) =
    .ok (false, false, false) := rfl

#print axioms offer_uses_empty_aliases
#print axioms refresh_catalog_loaded
#print axioms refresh_catalog_changed_reduce
end
end AuthzProof.ClientLaws
