module
public import AuthzProof.SchemaLinks

/-! §4.2. The supplied service is a protobuf symbol, not the logical API
name recorded in service options. Resolve it before checking extensions. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.CatalogInterpret

-- `service_index`: first matching service name in a schema.

theorem service_index_exact (schema : descriptor.schema.Schema) (target : Str) :
    ∃ out, descriptor.register.service_index schema target = .ok out ∧
      (match out with
       | none => ∀ s ∈ schema.services.val, s.name ≠ target
       | some k => ∃ (hk : k.val < schema.services.val.length),
           (schema.services.val[k.val]'hk).name = target ∧
           ∀ (j : Nat) (_hj : j < k.val),
             ∀ (hlen : j < schema.services.val.length),
               (schema.services.val[j]'hlen).name ≠ target) := by
  let len := schema.services.val.length
  have loopSpec : ∀ (n : Nat) (i : Std.Usize), i.val ≤ len → len - i.val = n →
      ∃ steps out, steps ≤ n + 1 ∧
        Runs (fun j => descriptor.register.service_index_loop.body schema target j) i steps
          (.ok out) ∧
        (match out with
         | none => ∀ j (hj : j < len), i.val ≤ j →
             (schema.services.val[j]'hj).name ≠ target
         | some k => ∃ (hk : k.val < len),
             i.val ≤ k.val ∧ (schema.services.val[k.val]'hk).name = target ∧
             ∀ (j : Nat) (hj : j < len), i.val ≤ j → j < k.val →
               (schema.services.val[j]'hj).name ≠ target) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro i hi hrem
      by_cases hlt : i.val < len
      · have hnextBound : i.val + (⟨1, by decide⟩ : Std.Usize).val < UScalarTy.Usize.size := by
          change i.val + 1 < UScalarTy.Usize.size
          have := schema.services.bound
          omega
        let next : Std.Usize := ⟨i.val + 1, hnextBound⟩
        have hnextVal : next.val = i.val + 1 := rfl
        have hinc : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok next := by
          simpa [next] using UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) hnextBound
        have hltVec : i < alloc.vec.Vec.len schema.services := by
          exact ShapeBound.below.mpr hlt
        have hidx : alloc.vec.Vec.index
            (core.slice.index.SliceIndexUsizeSlice descriptor.schema.Service)
            schema.services i = Result.ok (schema.services.val[i.val]'hlt) := by
          exact ShapeBound.index_eq schema.services i hlt
        by_cases same : (schema.services.val[i.val]'hlt).name = target
        · have heq : alloc.string.String.eq (schema.services.val[i.val]'hlt).name target = .ok true := by
            rw [AuthzProof.textEquality]
            simp [same]
          refine ⟨1, some i, by omega, ?_, ?_⟩
          · apply Runs.done
            unfold descriptor.register.service_index_loop.body
            simp [hltVec, hidx, heq]
          · refine ⟨hlt, Nat.le_refl _, same, ?_⟩
            intro j hj hge hltj
            omega
        · have heq : alloc.string.String.eq (schema.services.val[i.val]'hlt).name target = .ok false := by
            rw [AuthzProof.textEquality]
            simp [same]
          have hremNext : len - next.val = n - 1 := by
            rw [hnextVal]
            omega
          have hnextLe : next.val ≤ len := by rw [hnextVal]; omega
          obtain ⟨steps, out, bound, run, spec⟩ :=
            ih (n - 1) (by omega) next hnextLe hremNext
          have hstep : descriptor.register.service_index_loop.body schema target i =
              .ok (.cont next) := by
            unfold descriptor.register.service_index_loop.body
            simp [hltVec, hidx, heq, hinc]
          refine ⟨steps + 1, out, by omega, ?_, ?_⟩
          · apply Runs.cont (x' := next) hstep run
          · cases out with
            | none =>
              intro j hj hge
              by_cases hji : j = i.val
              · subst hji
                exact same
              · exact spec j hj (by omega)
            | some k =>
              obtain ⟨hk, hge, hkName, hbefore⟩ := spec
              refine ⟨hk, by omega, hkName, ?_⟩
              intro j hj hgej hltj
              by_cases hji : j = i.val
              · subst hji
                exact same
              · exact hbefore j hj (by omega) hltj
      · have hnot : ¬ i < alloc.vec.Vec.len schema.services := by
          rw [ShapeBound.below]
          omega
        have hdone : descriptor.register.service_index_loop.body schema target i =
            .ok (.done none) := by
          unfold descriptor.register.service_index_loop.body
          simp [hnot]
        refine ⟨1, none, by omega, ?_, ?_⟩
        · apply Runs.done hdone
        · intro j hj hge
          have : j < i.val := by omega
          omega
  obtain ⟨steps, out, bound, run, spec⟩ :=
    loopSpec len (⟨0, by decide⟩ : Std.Usize) (by simp) (by simp [len])
  refine ⟨out, ?_, ?_⟩
  · unfold descriptor.register.service_index
    unfold descriptor.register.service_index_loop
    have hb : steps ≤ LoopBound.steps (⟨0, by decide⟩ : Std.Usize) := by
      change steps ≤ UScalarTy.Usize.size - 0
      have := schema.services.bound
      omega
    exact run.iterate_eq hb
  · cases out with
    | none =>
      intro s hs
      obtain ⟨j, hjlt, rfl⟩ := List.mem_iff_getElem.mp hs
      exact spec j hjlt (by simp)
    | some k =>
      obtain ⟨hk, hge, hkName, hbefore⟩ := spec
      refine ⟨hk, hkName, ?_⟩
      intro j hj hlen
      exact hbefore j hlen (by simp) hj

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

theorem service_index_meaning (schema : descriptor.schema.Schema) (target : Str) :
    ∃ out, descriptor.register.service_index schema target = .ok out ∧
      ServiceIndexMeaning schema target out := by
  obtain ⟨out, heq, hspec⟩ := service_index_exact schema target
  refine ⟨out, heq, ?_⟩
  cases out with
  | none => exact hspec
  | some k =>
      obtain ⟨hk, hname, hbefore⟩ := hspec
      refine ⟨hk, hname, ?_⟩
      intro j hjlt hlen
      exact hbefore j hjlt hlen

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
