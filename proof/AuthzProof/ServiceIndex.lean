module
public import AuthzProof.SchemaLinks

/-! §4.2. The supplied service is a protobuf symbol, not the logical API
name recorded in service options. Resolve it before checking extensions. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.CatalogInterpret

/-- The decoded service lookup relation: `none` iff no service matches,
`some i` iff `i` is the first matching service index. -/
def ServiceIndexMeaning (schema : descriptor.schema.Schema) (target : Str)
    (out : Option Std.Usize) : Prop :=
  match out with
  | none => ∀ service ∈ schema.services.val, service.name ≠ target
  | some i => ∃ (hi : i.val < schema.services.val.length),
      (schema.services.val[i.val]'hi).name = target ∧
      ∀ (j : Nat), j < i.val → ∀ (hj : j < schema.services.val.length),
        (schema.services.val[j]'hj).name ≠ target

theorem service_index_meaning (schema : descriptor.schema.Schema) [h : NameTables.Indexed schema] (target : Str) :
    ∃ out, descriptor.schema.Schema.service_index schema target = .ok out ∧ ServiceIndexMeaning schema target out := by
  obtain ⟨out, run, at_⟩ := NameTables.service_index h target
  refine ⟨out, run, ?_⟩
  cases out with
  | none => exact at_
  | some i =>
    obtain ⟨x, here, e⟩ := at_
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp here
    refine ⟨lt, e, fun j before hj e' => ?_⟩
    have := NameTables.alone h.service_names (List.getElem?_eq_getElem hj) here (e'.trans e.symm)
    omega

end AuthzProof.CatalogInterpret

namespace AuthzProof.SchemaRules
open Gives

theorem selection_unique {s : Schema} {t : Str} {a b}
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
    apply UScalar.val_inj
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

end AuthzProof.SchemaRules
