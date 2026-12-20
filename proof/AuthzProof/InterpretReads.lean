module
public import AuthzProof.InterpretBounds
public import AuthzProof.WritableReads

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives

/-- The catalog retains the combined resources. The larger table is
available for resolving references, including imported resources. -/
def Supplies (bytes : Slice Std.U8) (service : Str) :
    Ans (Selection × Vec Member × Vec Resource × Vec Resource) → Prop :=
  Then (Combines bytes service) fun (p, ms, own) =>
    Then (AvailableResources p.schema own) fun available => Ok (p, ms, own, available)

def ValidGuards (s : Schema) (available : Vec Resource) : Ans Unit → Prop :=
  Then (Writable s available) fun reachable => GuardMessages s reachable.val

theorem validate_gives {bytes s} (decl : Declares bytes (.Ok s)) (available : Vec Resource)
    (room : available.val.length + s.messages.val.length + 1 < UScalarTy.Usize.size) :
    Gives Eq (descriptor.field_guards.validate s (alloc.vec.Vec.deref available))
      (ValidGuards s available) := by
  have linked := declared_linked decl
  obtain ⟨small, fit⟩ := declared_guard_bounds decl
  unfold descriptor.field_guards.validate ValidGuards
  refine tries (writable_gives linked fit _ room) (fun reachable _ => ?_) (fun _ => ⟨_, rfl, rfl⟩)
  exact guard_messages_give linked small fit reachable

def Guarded (bytes : Slice Std.U8) (service : Str) :
    Ans (Selection × Vec Member × Vec Resource × Vec Resource) → Prop :=
  Then (Supplies bytes service) fun (p, ms, own, available) =>
    Then (ValidGuards p.schema available) fun _ => Ok (p, ms, own, available)

set_option maxRecDepth 4096 in
theorem interpret_combined (bytes : Slice Std.U8) (service : Str) :
    PrefixOf (descriptor.register.Catalog.interpret bytes service) (Guarded bytes service) := by
  unfold descriptor.register.Catalog.interpret Guarded Supplies Combines Collects Selects
  simp only [then_then]
  refine prefix_then (decode_gives bytes) (fun s hs => ?_) (fun _ => rfl)
  have linked := declared_linked hs
  obtain ⟨i, hi, spec⟩ := CatalogInterpret.service_index_meaning s service.bytes
  simp only [textFrom, bind_ok, hi]
  have uniq : ∀ j, CatalogInterpret.ServiceIndexMeaning s service.bytes j ↔ j = i :=
    fun j => ⟨fun h => selection_unique h spec, fun h => h.symm ▸ spec⟩
  conv => arg 2; simp only [uniq, exists_eq_left]
  cases i with
  | none =>
    simp only [Refuse, then_err]
    exact ⟨.Err .MissingService, fun _ => Iff.rfl, fun _ h => by cases h; rfl⟩
  | some j =>
    obtain ⟨lt, _, _⟩ := spec
    have here := List.getElem?_eq_getElem lt
    have placed := linked.placed.services _ (List.getElem_mem lt)
    have file := List.getElem?_eq_getElem placed
    simp only [index_known here, index_known file, bind_ok, textClone]
    conv => arg 2; simp only [Within, here, file, Option.some.injEq, exists_eq_left', then_then]
    refine prefix_then (service_options_give linked placed) (fun opts decl => ?_) (fun _ => rfl)
    refine prefix_then (local_gives' linked _) (fun rs loc => ?_) (fun _ => rfl)
    refine prefix_then (of_iff (CatalogRegisterPhases.api_name_total_exact _ _) (CatalogRegisterPhases.api_name_exact _ _)) (fun logical _ => ?_) (fun _ => rfl)
    let p : Selection := ⟨s, j, s.files.val[s.services.val[j.val].file.val].package, opts, rs, logical⟩
    conv => arg 2; unfold Ok; rw [then_ok]
    refine prefix_then (members_give p linked lt) (fun ms hm => ?_) (fun _ => rfl)
    obtain ⟨count, facts⟩ := members_limits (p := p) here decl loc hm
    have few : ms.val.length ≤ 1099511627776 := Nat.le_trans count linked.wide.services
    have small : Limited ms.val := fun m h => (facts m h).1
    conv => arg 2; unfold Ok; rw [then_ok]
    refine prefix_then (combine_gives ms few small) (fun own combined => ?_) (fun _ => rfl)
    have bound := Nat.le_trans (combined_limit small combined) (Nat.mul_le_mul_left 2048 few)
    conv => arg 2; unfold Ok; rw [then_ok]
    refine prefix_then (available_gives linked own bound) (fun available hav => ?_) (fun _ => rfl)
    have room := available_room linked bound hav
    conv => arg 2; unfold Ok; rw [then_ok]
    refine prefix_then (validate_gives hs available room) (fun _ _ => ?_) (fun _ => rfl)
    exact ⟨_, fun _ => Iff.rfl, fun _ h => by cases h⟩

#print axioms interpret_combined
end AuthzProof.SchemaRules
