module
public import AuthzProof.GuardedResource
public import AuthzProof.ShapeReads
public import AuthzProof.DescriptorCopies
public import AuthzProof.ImportRoster

/-! §§4.2, 4.5. An imported RPC takes its shape from the resources of the API that implements it. A resource of the RPC's own package
    counts too when the RPC's name writes it and it has a guard: otherwise an API would serve the write and nobody would check the
    guard. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives

/-- A message that the API's own roster already takes a resource from. -/
def InRoster (roster : Vec Resource) (name : Str) : Prop := ∃ r ∈ roster.val, r.message = name

def ImportedResource (s : Schema) (package : Str) (rpc : Rpc) (roster rs : Vec Resource) (m : Message) : Ans (Vec Resource) → Prop :=
  Within s m.file fun f =>
  Pick (f.package = package ∧ ¬ InRoster roster m.name)
    (Then (ResourceOption s m f) fun
      | none => Ok rs
      | some v => fun o => ∃ a, ResourceDecl m.name v false a ∧ match a with
        | .Err _ => Ok rs o
        | .Ok r => Pick (NamesWriter r rpc.name.bytes.val)
            (Then (HasGuard s r) fun b => Pick (b = true) (Adds rs r Ok) (Ok rs)) (Ok rs) o)
    (Ok rs)

/-- The resources an imported RPC can be a standard method of. -/
def ImportResources (s : Schema) (package : Str) (rpc : Rpc) (roster : Vec Resource) : Ans (Vec Resource) → Prop :=
  Goes (ImportedResource s package rpc roster) Ok roster s.messages.val

theorem in_roster (roster : Vec Resource) (name : Str) :
    ∃ b, descriptor.register.is_resource_message roster name = .ok b ∧ (b = true ↔ InRoster roster name) := by
  refine Scan.any (descriptor.register.is_resource_message_loop.body name) (fun r => r.message = name) rfl (fun r _ => ?_) roster.val
  by_cases h : r.message = name
  · exact .inl ⟨h,on_ok.mpr ⟨_,rfl,on_ok.mpr ⟨_,textEquality _ _,ite_eq_left (decide_eq_true h)⟩⟩⟩
  · exact .inr ⟨h,on_ok.mpr ⟨_,rfl,on_ok.mpr ⟨_,textEquality _ _,ite_eq_right (mt of_decide_eq_true h)⟩⟩⟩

theorem sized_name {r : Resource} (size : SizedResource r) : NameRoom r := by
  have bound : DescriptorSize.limit + 11 < UScalarTy.Usize.size := by decide
  exact ⟨Nat.lt_of_le_of_lt (Nat.add_le_add_right size.2.1 11) bound,Nat.lt_of_le_of_lt (Nat.add_le_add_right size.2.2.1 11) bound⟩

/-- What one message adds: nothing, or its own resource, which the name writes and which has a guard. -/
theorem ImportedResource.ok {s package rpc roster rs m w} (h : ImportedResource s package rpc roster rs m (.Ok w)) :
    w = rs ∨ ∃ r f v, w.val = rs.val ++ [r] ∧ s.files.val[m.file.val]? = some f ∧ f.package = package ∧
      ResourceOption s m f (.Ok (some v)) ∧ ResourceDecl m.name v false (.Ok r) ∧ NamesWriter r rpc.name.bytes.val ∧
      HasGuard s r (.Ok true) := by
  obtain ⟨f,here,⟨⟨pkg,_⟩,h⟩ | ⟨_,eq⟩⟩ := h
  case inr => cases eq; exact .inl rfl
  obtain ⟨_ | v,ann,h⟩ := Then.ok h
  · cases h; exact .inl rfl
  obtain ⟨_ | _,read,h⟩ := h
  case Err => cases h; exact .inl rfl
  rcases h with ⟨writes,h⟩ | ⟨_,eq⟩
  case inr => cases eq; exact .inl rfl
  obtain ⟨_,shape,⟨yes,_,eq,same⟩ | ⟨_,eq⟩⟩ := Then.ok h
  · cases same; cases yes; exact .inr ⟨_,f,v,eq,here,pkg,ann,read,writes,shape⟩
  · cases eq; exact .inl rfl

theorem ImportResources.all {s package rpc roster rs} {P : Resource → Prop} (old : ∀ r ∈ roster.val, P r)
    (new : ∀ m f v r, ResourceOption s m f (.Ok (some v)) → ResourceDecl m.name v false (.Ok r) → P r)
    (h : ImportResources s package rpc roster (.Ok rs)) : ∀ r ∈ rs.val, P r := by
  have kept := Goes.through h (fun v => ∀ r ∈ v.val, P r) old (fun m _ v w good step => ?_)
  · obtain ⟨_,good,same⟩ := kept; cases same; exact good
  rcases ImportedResource.ok step with rfl | ⟨r,_,_,eq,_,_,ann,read,_⟩
  · exact good
  · intro x mem
    rw [eq] at mem
    rcases List.mem_append.mp mem with old | last
    · exact good x old
    · cases List.mem_singleton.mp last; exact new _ _ _ _ ann read

theorem import_resources_sized {s package rpc roster rs} (sizes : ∀ r ∈ roster.val, SizedResource r)
    (h : ImportResources s package rpc roster (.Ok rs)) : ∀ r ∈ rs.val, SizedResource r :=
  h.all sizes fun _ _ _ _ ann read => resource_sized (annotation_fit ann) read

theorem import_resources_gives {s : Schema} (linked : Ready s) (fits : FitsPackage s)
    (options : ∀ m ∈ s.messages.val, ∀ c ∈ m.fields.val, Fit c.options)
    (fields : SchemaTotalBound.schemaFields s ≤ 16777216) (package : Str) (rpc : Rpc) (roster : Vec Resource)
    (room : roster.val.length + s.messages.val.length < UScalarTy.Usize.size) :
    Gives Eq (descriptor.register.Schema.import_resources s package rpc roster) (ImportResources s package rpc roster) := by
  classical
  have wide : ∀ m ∈ s.messages.val, m.file.val < s.files.val.length := linked.message_file
  unfold descriptor.register.Schema.import_resources
  refine known (d := roster) (alloc.vec.CloneVec.clone_eq_self_iff.mpr fun _ _ => CatalogReady.resource_same _) (known rfl (each (body := fun x =>
      descriptor.register.Schema.import_resources_loop.body s.extension_package s.tags s.core_client s.files s.messages s.enums s.services s.extensions
        s.file_names s.symbols s.links s.annotators package rpc roster x.1 x.2)
    (fun xs rs => (∀ m ∈ xs, m ∈ s.messages.val) ∧ rs.val.length + xs.length < UScalarTy.Usize.size)
    (fun _ _ => known rfl (ret (.done rfl))) (fun m ms rs inv => ⟨?_,?_⟩) s.messages.val _ ⟨fun _ h => h,room⟩))
  · have here := List.getElem?_eq_getElem (wide m (inv.1 m (by simp)))
    refine known rfl (within_gives here (known (index_known here) ?_))
    have ne : core.cmp.PartialEq.ne.trait_default alloc.string.PartialEqString (s.files.val[m.file.val]'(wide m (inv.1 m (by simp)))).package package =
        .ok (!decide ((s.files.val[m.file.val]'(wide m (inv.1 m (by simp)))).package = package)) := stringNe _ _
    obtain ⟨known_,seen,member⟩ := in_roster roster m.name
    refine known ne ?_
    by_cases own : (s.files.val[m.file.val]'(wide m (inv.1 m (by simp)))).package = package
    case neg =>
      rw [pick_false (fun h => own h.1)]
      exact becomes (ite_eq_left (by simp [own])) (ret .on)
    refine becomes (ite_eq_right (by simp [own])) (known seen ?_)
    cases known_ with
    | true =>
      rw [pick_false (fun h => h.2 (member.mp rfl))]
      exact ret .on
    | false =>
      rw [pick_true ⟨own,mt member.mpr Bool.false_ne_true⟩]
      unfold ResourceOption
      refine tries (annotation_gives here _ _ linked.resource) (fun v ann => ?_) (fun _ => ⟨_,rfl,Turned.err rfl⟩)
      cases v with
      | none => exact ret .on
      | some v =>
        refine bind_fact (resource_gives m.name (annotation_fit ann) false) fun a read => ?_
        cases a with
        | Err => exact ret .on
        | Ok r =>
          have size := resource_sized (annotation_fit ann) read
          refine known rfl (pick_test (names_writer_exact rpc.name (sized_name size)) (fun _ => ?_) (fun _ => ret .on))
          refine tries (guarded_gives ⟨linked,fits,size.2.2.1,options⟩ fields) (fun b _ => ?_) (fun _ => ⟨_,rfl,Turned.err rfl⟩)
          refine pick (fun _ => push_gives (by have := inv.2; simp only [List.length_cons] at this; dsimp only; omega) fun _ _ => ret .on) (fun _ => ret .on)
  · intro w step
    have grew : w.val.length ≤ rs.val.length + 1 := by
      rcases ImportedResource.ok step with rfl | ⟨_,_,_,eq,_⟩
      · omega
      · rw [eq]; simp
    simp only [List.length_cons] at inv
    exact ⟨fun a h => inv.1 a (by simp [h]),by omega⟩
end AuthzProof.SchemaRules
