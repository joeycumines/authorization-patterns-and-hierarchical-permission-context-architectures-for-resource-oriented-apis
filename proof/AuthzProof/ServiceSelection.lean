module
public import AuthzProof.CollectReads

@[expose] public section
open Aeneas.Bounded authz

namespace AuthzProof.SchemaRules
open Gives

/-- The selected service and its declarations before sibling services are combined. -/
structure Selection where
  schema : Schema
  index : Std.Usize
  package : Text
  options : ServiceOptions
  resources : Vec Resource
  logical : Option Text

def Selects (bytes : Slice Std.U8) (service : Str) : Ans Selection → Prop :=
  Then (Declares bytes) fun s o =>
    ∃ i, CatalogInterpret.ServiceIndexMeaning s service.bytes i ∧
      match i with
      | none => Refuse .MissingService o
      | some j => ∃ v, s.services.val[j.val]? = some v ∧
        Within s v.file (fun f =>
          Then (ServiceDeclares s v) fun opts =>
          Then (LocalResources s f.package) fun rs =>
          Then (AuthzProof.Service.ApiNameResult rs.val opts.api) fun logical =>
          Ok ⟨s, j, f.package, opts, rs, logical⟩) o

theorem selection_unique {s : Schema} {t : Text} {a b}
    (ha : CatalogInterpret.ServiceIndexMeaning s t a)
    (hb : CatalogInterpret.ServiceIndexMeaning s t b) : a = b := by
  cases a <;> cases b
  · rfl
  · obtain ⟨h, e, _⟩ := hb
    exact (ha _ (List.getElem_mem h) e).elim
  · obtain ⟨h, e, _⟩ := ha
    exact (hb _ (List.getElem_mem h) e).elim
  · obtain ⟨h, e, l⟩ := ha
    obtain ⟨k, d, r⟩ := hb
    congr 1
    apply (usize_is _ _ _).mpr
    exact Nat.le_antisymm (Nat.le_of_not_lt fun lt => l _ lt k d) (Nat.le_of_not_lt fun lt => r _ lt h e)

/-- A prefix of interpretation either refuses with that very error or passes its
unique output on. This makes no claim yet about termination after selection. -/
def PrefixOf {α : Type} (x : Result (Ans descriptor.Catalog)) (P : Ans α → Prop) : Prop :=
  ∃ r, (∀ y, P y ↔ y = r) ∧ ∀ e, r = .Err e → x = .ok (.Err e)

theorem prefix_then {α β : Type} {x : Result (Ans α)} {P} {Q : α → Ans β → Prop}
    {g : core.ops.control_flow.ControlFlow (Ans Never) α → Result (Ans descriptor.Catalog)}
    (hx : Gives Eq x P) (on : ∀ a, P (.Ok a) → PrefixOf (g (.Continue a)) (Q a))
    (off : ∀ e, g (.Break (.Err e)) = .ok (.Err e)) :
    PrefixOf (x >>= fun r => core.result.Result.Insts.CoreOpsTry.branch r >>= g) (Then P Q) := by
  obtain ⟨r, _, rfl, rfl, u⟩ := hx
  cases r with
  | Ok a =>
    obtain ⟨b, v, w⟩ := on a ((u _).mpr rfl)
    exact ⟨b, by simp [Then, u, v], w⟩
  | Err e =>
    exact ⟨.Err e, by simp [Then, u], fun _ h => by cases h; exact off e⟩

set_option maxRecDepth 4096 in
theorem interpret_selection (bytes : Slice Std.U8) (service : Str) :
    PrefixOf (descriptor.register.Catalog.interpret bytes service) (Selects bytes service) := by
  unfold descriptor.register.Catalog.interpret Selects
  refine prefix_then (decode_gives bytes) (fun s hs => ?_) (fun _ => rfl)
  have linked := declared_linked hs
  obtain ⟨i, hi, spec⟩ := CatalogInterpret.service_index_meaning s service.bytes
  simp only [textFrom, bind_ok, hi]
  have uniq : ∀ j, CatalogInterpret.ServiceIndexMeaning s service.bytes j ↔ j = i :=
    fun j => ⟨fun h => selection_unique h spec, fun h => h.symm ▸ spec⟩
  conv => arg 2; simp only [uniq, exists_eq_left]
  cases i with
  | none => exact ⟨.Err .MissingService, fun _ => Iff.rfl, fun _ h => by cases h; rfl⟩
  | some j =>
    obtain ⟨lt, _, _⟩ := spec
    have here := List.getElem?_eq_getElem lt
    have placed := linked.placed.services _ (List.getElem_mem lt)
    have file := List.getElem?_eq_getElem placed
    simp only [index_known here, index_known file, bind_ok, textClone]
    conv => arg 2; simp only [Within, here, file, Option.some.injEq, exists_eq_left']
    refine prefix_then (service_options_give linked placed) (fun opts _ => ?_) (fun _ => rfl)
    refine prefix_then (local_gives' linked _) (fun rs _ => ?_) (fun _ => rfl)
    refine prefix_then (of_iff (CatalogRegisterPhases.api_name_total_exact _ _) (CatalogRegisterPhases.api_name_exact _ _)) (fun logical _ => ?_) (fun _ => rfl)
    exact ⟨_, fun _ => Iff.rfl, fun _ h => by cases h⟩

#print axioms interpret_selection
end AuthzProof.SchemaRules
