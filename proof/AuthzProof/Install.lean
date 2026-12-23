module
public import AuthzProof.EtagStorage
public import AuthzProof.Deployment

/-! §3.7, §4.2. Registration on the pinned machine. `Resident` concerns
    only live Rust allocations. In particular a caller is not asked to
    check an ETag size, a child index, or a handler roster. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof
open Gives SchemaRules CatalogExtraLaws

def Resident (c : descriptor.Catalog) : Prop := Etag.StorageCost.live c ≤ Storage.userEnd

namespace Etag
open StorageCost

theorem item_le {xs : List α} {x} (mem : x ∈ xs) (weight : α → Nat) :
    weight x ≤ items weight xs := by
  induction xs with
  | nil => cases mem
  | cons y ys ih =>
    simp only [items,List.length_cons,List.map_cons,List.sum_cons] at ih ⊢
    rcases List.mem_cons.mp mem with rfl | rest
    · omega
    have := ih rest;omega

theorem writer_indices {c} (facts : CatalogFacts c) (live : Resident c) : FitsMethods c.methods := by
  intro m hm w hw row hr f hf i hi
  have closed := (facts.methods m hm).2.2.1 w hw
  have index := closed.2.2 row hr f hf i hi
  have rows : w.shape.messages.val.length ≤ method m := by
    have lower : w.shape.messages.val.length ≤ items rowCost w.shape.messages.val := Nat.le_add_right ..
    simp only [method,hw,StorageCost.optional,writerCost];omega
  have charged := item_le hm method
  have upper : items method c.methods.val ≤ Storage.userEnd :=
    Nat.le_trans (Nat.le_add_left ..) live
  have room : Storage.userEnd + 21 < UScalarTy.Usize.size := by decide
  omega

def Tag (c : descriptor.Catalog) (t : Str) := t.bytes.val = etagSpec c

theorem exact_tag {c} (facts : CatalogFacts c) (live : Resident c) :
    Gives Eq (server.etag.descriptor_etag c) (Tag c) := by
  obtain ⟨t,run,eq⟩ := catalog_etag_exact c (writer_indices facts live) (StorageCost.fits live)
  exact ⟨t,_,run,rfl,fun other =>
    ⟨fun h => NameParse.str_ext (h.trans eq.symm),fun e => e.symm ▸ eq⟩⟩

theorem interpreted_tag {bytes service tags advisory lite c}
    (decl : CatalogMeaning MethodReaders bytes service tags advisory lite (.Ok c)) (live : Resident c) :
    Gives Eq (server.etag.descriptor_etag c) (Tag c) :=
  exact_tag (catalog_facts decl).2.2.2 live

end Etag

namespace Deployment

abbrev Registered := core.result.Result server.Server policy.expand.PolicyError

def Registration (s : store.Store) (h : server.Handlers) (errors : policy.ErrorPolicy) (out : Registered) :=
  ∃ t, Etag.Tag s.catalog t ∧ Pick (Ready s h)
    (· = core.result.Result.Ok (server.Server.mk t s h errors)) (· = .Err .MissingHandler) out

theorem register_exact (s : store.Store) (h : server.Handlers) (errors : policy.ErrorPolicy)
    (facts : CatalogFacts s.catalog) (live : Resident s.catalog) :
    Gives Eq (server.Server.register s h errors) (Registration s h errors) := by
  classical
  rw [register]
  exact bind_fact (Etag.exact_tag facts live) fun _ _ => pick (fun _ => ret rfl) (fun _ => ret rfl)

theorem register_interpreted {bytes service tags} (s : store.Store)
    (decl : CatalogMeaning MethodReaders bytes service tags false false (.Ok s.catalog))
    (live : Resident s.catalog) (h : server.Handlers) (errors : policy.ErrorPolicy) :
    Gives Eq (server.Server.register s h errors) (Registration s h errors) :=
  register_exact s h errors (catalog_facts decl).2.2.2 live

#print axioms Etag.exact_tag
#print axioms register_exact
end Deployment
end AuthzProof
