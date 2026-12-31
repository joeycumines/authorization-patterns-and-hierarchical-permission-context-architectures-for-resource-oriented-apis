module
public import AuthzProof.CanonicalReads
public import AuthzProof.CanonicalExact
public import AuthzProof.CatalogFacts
public import AuthzProof.Deployment

/-! §3.7, §4.2. Registration on the pinned machine. `Resident` concerns
    only live Rust allocations. In particular a caller is not asked to
    check an ETag size, a child index, or a handler roster. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof
open Gives SchemaRules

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

theorem writer_indices {c} (facts : CatalogFacts c) (live : Resident c) :
    ∀ m ∈ c.methods.val, ∀ w, m.writer = some w → Canonical.Rooms w.shape.messages.val := by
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

theorem spellable {c} (facts : CatalogFacts c) (live : Resident c) : Canonical.Spellable c :=
  ⟨facts.indexed,facts.types,facts.names,writer_indices facts live,live⟩

/-- The version of a catalog: the SHA-256 digest of its canonical spelling, in hexadecimal and quoted. -/
def Tag (c : descriptor.Catalog) (t : Str) :=
  ∃ out, Canonical.Canonical c out ∧ Sha256.nats t.bytes.val = Sha256.quoted (Sha256.nats out)

theorem Tag.unique {c t u} (h : Tag c t) (g : Tag c u) : t = u := by
  obtain ⟨x,hx,ht⟩ := h
  obtain ⟨y,hy,hu⟩ := g
  cases hx.unique hy
  exact NameParse.str_ext (Sha256.nats_inj (ht.trans hu.symm))

theorem exact_tag {c} (facts : CatalogFacts c) (live : Resident c) :
    Gives Eq (server.etag.descriptor_etag c) (Tag c) := by
  obtain ⟨out,t,form,run,eq⟩ := Canonical.etag_exact (spellable facts live)
  exact ⟨t,_,run,rfl,fun other => ⟨fun h => h.unique ⟨out,form,eq⟩,fun e => e.symm ▸ ⟨out,form,eq⟩⟩⟩

/-- **The version says what the catalog says.** Catalogs with the same
    interpretation have the same version. If they have the same version, they
    have the same interpretation, unless the two spellings are a collision of
    SHA-256. -/
theorem same_tag {a b t u} (ta : Tag a t) (tb : Tag b u) :
    (Canonical.Same a b → t = u) ∧
    (t = u → Canonical.Same a b ∨ ∃ x y, Canonical.Canonical a x ∧ Canonical.Canonical b y ∧ x ≠ y ∧
      Sha256.hash (Sha256.nats x) = Sha256.hash (Sha256.nats y)) := by
  obtain ⟨x,hx,ht⟩ := ta
  obtain ⟨y,hy,hu⟩ := tb
  constructor
  · intro same
    cases (Canonical.canonical_iff hx hy).mpr same
    exact NameParse.str_ext (Sha256.nats_inj (ht.trans hu.symm))
  · rintro rfl
    by_cases eq : x = y
    · exact .inl ((Canonical.canonical_iff hx hy).mp eq)
    · exact .inr ⟨x,y,hx,hy,eq,Sha256.quoted_inj (ht.symm.trans hu)⟩

theorem Tag.ascii {c t} (h : Tag c t) : ∀ x ∈ t.bytes.val, x.val = 34 ∨ 48 ≤ x.val ∧ x.val < 58 ∨ 97 ≤ x.val ∧ x.val < 103 := by
  obtain ⟨out,_,eq⟩ := h
  exact fun x mem => Sha256.plain _ _ (by rw [← eq]; exact List.mem_map.mpr ⟨x,mem,rfl⟩)

theorem interpreted_tag {bytes service tags advisory lite c}
    (decl : CatalogMeaning MethodReaders bytes service tags advisory lite (.Ok c)) (live : Resident c) :
    Gives Eq (server.etag.descriptor_etag c) (Tag c) :=
  exact_tag (catalog_facts decl).2.2.2 live

end Etag

namespace Deployment

abbrev Registered := core.result.Result server.Server policy.expand.PolicyError

def Registration (s : store.Store) (h : server.Handlers) (errors : policy.ErrorPolicy) (out : Registered) :=
  ∃ t, Etag.Tag s.catalog t ∧ Pick (Ready s h)
    (· = core.result.Result.Ok (server.Server.mk t (UsualDomain s.catalog) s h errors)) (· = .Err .MissingHandler) out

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
#print axioms Etag.same_tag
#print axioms register_exact
end Deployment
end AuthzProof
