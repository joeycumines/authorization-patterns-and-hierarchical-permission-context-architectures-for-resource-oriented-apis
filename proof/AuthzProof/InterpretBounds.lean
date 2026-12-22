module
public import AuthzProof.AvailableReads
public import AuthzProof.GuardBounds

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.SchemaRules
open Gives DescriptorSize

/-- Bound an ordered traversal by charging each visited declaration once.
The finalizer can project an accumulator or wrap it in a larger result. -/
theorem traversal_bound {σ α β : Type} {step : σ → α → Ans σ → Prop}
    {stop : σ → Ans β → Prop} {xs : List α} {init : σ} {result : β}
    (run : Goes step stop init xs (.Ok result)) (size : σ → Nat) (cost total : Nat)
    (finish : ∀ v, stop v (.Ok result) → total ≤ size v)
    (grow : ∀ x ∈ xs, ∀ v w, step v x (.Ok w) → size w ≤ size v + cost) :
    total ≤ size init + xs.length * cost := by
  induction xs generalizing init with
  | nil =>
    cases run with
    | nil h => simpa using finish _ h
  | cons x xs ih =>
    cases run with
    | on h tail =>
      have one := grow x (by simp) _ _ h
      have rest := ih tail fun y hy => grow y (List.mem_cons_of_mem _ hy)
      rw [List.length_cons, Nat.succ_mul]
      omega

theorem available_room {s : Schema} {own available : Vec Resource} (linked : Linked s)
    (small : own.val.length ≤ 2048 * 1099511627776)
    (h : AvailableResources s own (.Ok available)) :
    available.val.length + s.messages.val.length + 1 < UScalarTy.Usize.size := by
  obtain ⟨rs, messages, files⟩ := Then.ok h
  have count := messages_length rs messages
  have limit := traversal_bound files (fun v => v.val.length) 16777216 available.val.length
    (fun _ eq => by cases eq; exact Nat.le_refl _)
    (fun f hf _ _ step => file_resource_length (linked.sound f hf) step _ rfl)
  have := linked.wide.messages
  have few := linked.few
  have big : 2048 * 1099511627776 + 2 * 1099511627776 + 16777216 * 16777216 + 1 <
      UScalarTy.Usize.size := by decide
  omega

theorem service_import_bound {s svc opts} (decl : ServiceDeclares s svc (.Ok opts)) :
    opts.imported.val.length ≤ 16777216 := by
  obtain ⟨_, _, _, _, h⟩ := decl
  obtain ⟨v, ann, h⟩ := Then.ok h
  cases v with
  | none => cases h; simp
  | some v =>
    obtain ⟨_,_,h⟩ := Then.ok h
    obtain ⟨entries, kids, run⟩ := Then.ok h
    have count := Nat.le_trans (kids_count kids)
      (Nat.le_trans (SchemaTotalBound.allCostAt_le_allCost _ _) (annotation_fit ann))
    have bound := traversal_bound run (fun es => es.val.length) 1 opts.imported.val.length
      (by
        intro es stop
        obtain ⟨_, _, e⟩ := Then.ok stop
        cases e
        exact Nat.le_refl _) (by
        intro x _ es es' st
        obtain ⟨_, _, st⟩ := Then.ok st
        obtain ⟨_, _, st⟩ := Then.ok st
        obtain ⟨_, _, st⟩ := Then.ok st
        rcases st with ⟨_, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, st⟩⟩
        · cases h
        · cases h
        obtain ⟨_, _, ⟨_, h⟩ | ⟨_, w, hw, e⟩⟩ := Then.ok st
        · cases h
        · cases e; simp [hw])
    simp at bound
    exact Nat.le_trans bound count

theorem members_valid {s : Schema} {ms : Vec Member}
    (services : s.services.val.length ≤ 16777216)
    (count : ms.val.length ≤ s.services.val.length) (facts : MemberFacts s ms.val) :
    ms.val.length ≤ 16777216 ∧ ∀ m ∈ ms.val,
      m.1.val < s.services.val.length ∧ m.2.1.imported.val.length ≤ 16777216 := by
  refine ⟨Nat.le_trans count services, fun m hm => ?_⟩
  obtain ⟨_, svc, here, opts⟩ := facts m hm
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp here
  exact ⟨lt, service_import_bound opts⟩

end AuthzProof.SchemaRules
#print axioms AuthzProof.SchemaRules.available_room
#print axioms AuthzProof.SchemaRules.service_import_bound
