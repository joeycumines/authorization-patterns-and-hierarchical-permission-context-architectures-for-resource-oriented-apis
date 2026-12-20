module
public import AuthzProof.PlanGuards

/-! What an upsert reports, and how the items are reserved and named, once every check is collected (§§4.1 to 4.3). -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
open scoped Classical

set_option linter.deprecated.syntax false
set_option linter.deprecated false

namespace AuthzProof.PlanSettled
open Triple RequestTree PlanRules PlanPaths PlanTexts PlanValues PlanItems PlanAddress PlanNames PlanPlaces PlanChecks PlanWrites PlanGuards
open Alternation (Regular)

variable (m : request.Message) (d : descriptor.Method) (aliases : Slice alias.Alias)

/-! ## What an upsert reports -/

/-- Checks of an upsert: one indirect name among them, and all report the method's own permission. -/
noncomputable def settled (cs : List request.Check) : List request.Check :=
  if ∃ x ∈ cs, x.indirect = true then cs.map fun c => { c with reported := ServerHelpers.methodKeySpec d } else cs

variable {d aliases} in
theorem _root_.AuthzProof.PlanChecks.Held.made {U : Prop} {ws cs} (h : Held aliases ws cs) (no : ¬ U) : Made d aliases.val U ws cs :=
  ⟨h.1, fun c hc => by rw [if_neg fun u => no u.1]; exact h.2 c hc⟩

variable {d aliases} in
theorem _root_.AuthzProof.PlanChecks.Held.settles {U : Prop} {ws cs} (h : Held aliases ws cs) (yes : U) :
    Made d aliases.val U ws (settled d cs) := by
  unfold settled
  split
  · rename_i some_indirect
    refine ⟨⟨by rw [List.length_map]; exact h.1.1, fun i x y hx hy => ?_⟩, fun c hc => ?_⟩
    · rw [List.getElem?_map] at hy
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hy
      exact h.1.2 i x c hx hc
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
      obtain ⟨y, hy, ind⟩ := some_indirect
      rw [if_pos ⟨yes, _, List.mem_map.mpr ⟨y, hy, rfl⟩, ind⟩]
  · rename_i none_indirect
    exact ⟨h.1, fun c hc => by rw [if_neg fun u => none_indirect u.2]; exact h.2 c hc⟩

theorem any_indirect_any (cs : Slice request.Check) : ⦃⌜True⌝⦄ request.any_indirect cs
    ⦃⇓? r => ⌜r = true ↔ ∃ x ∈ cs.val, x.indirect = true⌝⦄ := by
  have walk := loop_partial (body := fun it => request.any_indirect_loop.body it)
    (fun it => (∃ x ∈ it.remaining, x.indirect = true) ↔ ∃ x ∈ cs.val, x.indirect = true)
    (fun r => r = true ↔ ∃ x ∈ cs.val, x.indirect = true)
    (by
      intro it inv
      unfold request.any_indirect_loop.body
      asks
      · have e := GuardsStand.finished ‹_› ‹_›
        rw [← inv, e]; simp
      · have e := GuardsStand.advanced ‹_› ‹_›
        rw [← inv, e]; simp_all
      · have e := GuardsStand.advanced ‹_› ‹_›
        rw [← inv, e]; simp_all)
    ⟨cs.val⟩ Iff.rfl
  exact walk

theorem method_key_any : ⦃⌜True⌝⦄ server.method_key d ⦃⇓? k => ⌜k = ServerHelpers.methodKeySpec d⌝⦄ :=
  partial_iff.mpr fun _ _ e => by rw [ServerHelpers.method_key_exact] at e; cases e; rfl

theorem report_update_any (cs : alloc.vec.Vec request.Check) : ⦃⌜True⌝⦄ request.report_update d cs
    ⦃⇓? r => ⌜r.val = settled d cs.val⌝⦄ := by
  have one := any_indirect_any
  have two := method_key_any d
  have walk := fun key => loop_partial
    (body := fun (s : alloc.vec.Vec request.Check × Std.Usize) => request.report_update_loop.body key s.1 s.2)
    (fun s => s.1.val.length = cs.val.length ∧ ∀ k : Nat, s.1.val[k]? =
      if k < s.2.val then cs.val[k]?.map fun c => { c with reported := key } else cs.val[k]?)
    (fun r => r.val = cs.val.map fun c => { c with reported := key })
    (by
      rintro ⟨cur, i⟩ ⟨len, inv⟩
      dsimp only at len inv ⊢
      unfold request.report_update_loop.body
      asks [index_mut_any]
      · rename _ ∧ ∀ y, _ = _ => edit
        rename UScalar.val _ = i.val + 1 => next
        obtain ⟨at_i, edit⟩ := edit
        have here := inv i.val
        rw [at_i, if_neg (Nat.lt_irrefl _)] at here
        refine ⟨by rw [edit, List.length_set, len], fun k => ?_⟩
        rw [edit, List.getElem?_set, next]
        by_cases e : i.val = k
        · subst e
          rw [if_pos rfl, if_pos (List.getElem?_eq_some_iff.mp at_i).1, if_pos (Nat.lt_succ_self _), ← here]
          rfl
        · have : (k < i.val + 1) = (k < i.val) := propext (by omega)
          rw [if_neg e, inv k]; simp only [this]
      · have ge : ¬ i.val < cur.val.length := ‹¬ i < _›
        refine List.ext_getElem? fun k => ?_
        rw [inv k, List.getElem?_map]
        split
        · rfl
        · rw [List.getElem?_eq_none (by omega)]; rfl)
    (cs, ⟨0, by decide⟩) ⟨rfl, fun k => by simp⟩
  unfold request.report_update request.report_update_loop
  asks [one, two, walk]
  all_goals clear one two walk
  · intro told
    rename _ = ServerHelpers.methodKeySpec d => key
    rename _ = true ↔ _ => some_indirect
    rw [alloc.vec.Vec.deref_eq] at some_indirect
    rw [told, settled, if_pos (some_indirect.mp ‹_›), key]
  · rename _ = true ↔ _ => some_indirect
    rw [alloc.vec.Vec.deref_eq] at some_indirect
    rw [settled, if_neg fun h => ‹¬ _ = true› (some_indirect.mpr h)]

/-! ## The items, settled -/

/-- What the items hold once what they report is settled, and what each is named so far. -/
structure Stood (U : Nat → Prop) (its : Nat → List Want) (bad here : Nat → Prop) (named : Nat → Option request.Address → Prop)
    (l : List request.Item) : Prop where
  each : ∀ (i : Nat) it, l[i]? = some it → Made d aliases.val (U i) (its i) it.checks.val ∧ (it.invalid = true ↔ bad i) ∧ named i it.address
  beyond : ∀ i, l.length ≤ i → its i = [] ∧ ¬ bad i
  long : ∀ i, i < l.length ↔ ∃ j, i ≤ j ∧ here j

/-- A batch update may create any of its items. -/
def Upserts (i : Nat) : Prop := Standard d .BatchUpdate ∧ ∃ w, d.writer = some w ∧ upserts m d w i = true

theorem report_items_any {its bad here} (items : alloc.vec.Vec request.Item) (stand : Stand aliases its bad here items.val) :
    ⦃⌜True⌝⦄ request.report_item_updates m d items
    ⦃⇓? r => ⌜Stood d aliases (Upserts m d) its bad here (fun _ o => o = none) r.val⌝⦄ := by
  have one := is_standard_any d
  have plain : (∀ i, ¬ Upserts m d i) → Stood d aliases (Upserts m d) its bad here (fun _ o => o = none) items.val := fun no =>
    ⟨fun i it h => by obtain ⟨a, b, c⟩ := stand.each i it h; exact ⟨a.made (no i), b, c⟩, stand.beyond, stand.long⟩
  have walk := fun w (own : d.writer = some w) (batch : Standard d .BatchUpdate) => loop_partial
    (body := fun (s : alloc.vec.Vec request.Item × Std.Usize) => request.report_each_update_loop.body m d w s.1 s.2)
    (fun s => s.1.val.length = items.val.length ∧ ∀ (k : Nat) new, s.1.val[k]? = some new → ∃ it, items.val[k]? = some it ∧
      new.checks.val = (if k < s.2.val ∧ upserts m d w k = true then settled d it.checks.val else it.checks.val) ∧
      new.invalid = it.invalid ∧ new.address = it.address)
    (fun r => Stood d aliases (Upserts m d) its bad here (fun _ o => o = none) r.val)
    (by
      rintro ⟨cur, i⟩ ⟨len, inv⟩
      dsimp only at len inv ⊢
      have two := writer_upsert_any m d w
      have three := report_update_any d
      unfold request.report_each_update_loop.body request.report_item_update
      asks [two, three, index_mut_any]
      all_goals clear two three
      · rename _ ∧ ∀ y, _ = _ => edit
        rename _ = settled d _ => told
        rename UScalar.val _ = i.val + 1 => next
        obtain ⟨at_i, edit⟩ := edit
        refine ⟨by rw [edit, List.length_set, len], fun k new at_k => ?_⟩
        rw [edit, List.getElem?_set] at at_k
        by_cases e : i.val = k
        · subst e
          rw [if_pos rfl, if_pos (List.getElem?_eq_some_iff.mp at_i).1] at at_k
          cases at_k
          obtain ⟨it, a, b, c⟩ := inv _ _ at_i
          rw [if_neg fun h => Nat.lt_irrefl _ h.1] at b
          refine ⟨it, a, ?_, c⟩
          rw [next, if_pos ⟨Nat.lt_succ_self _, by simp_all⟩, told, b]
        · rw [if_neg e] at at_k
          have : (k < i.val + 1) = (k < i.val) := propext (by omega)
          rw [next]; simp only [this]; exact inv k new at_k
      · rename UScalar.val _ = i.val + 1 => next
        refine ⟨len, fun k new at_k => ?_⟩
        obtain ⟨it, a, b, c⟩ := inv k new at_k
        refine ⟨it, a, ?_, c⟩
        rw [b, next]
        by_cases e : i.val = k
        · subst e; rw [if_neg fun h => Nat.lt_irrefl _ h.1, if_neg fun h => by simp_all]
        · have : (k < i.val + 1) = (k < i.val) := propext (by omega)
          simp only [this]
      · have ge : ¬ i.val < cur.val.length := ‹¬ i < _›
        refine ⟨fun k new at_k => ?_, by rw [len]; exact stand.beyond, by rw [len]; exact stand.long⟩
        obtain ⟨it, a, b, c, e⟩ := inv k new at_k
        obtain ⟨held, mark, address⟩ := stand.each k it a
        have lt := (List.getElem?_eq_some_iff.mp at_k).1
        refine ⟨?_, by rw [c]; exact mark, by rw [e]; exact address⟩
        rw [b]
        by_cases up : upserts m d w k = true
        · rw [if_pos ⟨by omega, up⟩]; exact held.settles ⟨batch, w, own, up⟩
        · rw [if_neg fun h => up h.2]
          exact held.made fun ⟨_, x, hx, yes⟩ => by rw [own] at hx; cases hx; exact up yes)
    (items, ⟨0, by decide⟩) ⟨rfl, fun k new h => ⟨new, h, by simp, rfl, rfl⟩⟩
  unfold request.report_item_updates request.report_each_update request.report_each_update_loop
  asks [one, walk]
  all_goals clear one walk
  · exact plain fun i ⟨_, w, own, _⟩ => by simp_all
  · intro _; assumption
  · intro told; exact told.mp ‹_›
  · rename _ = true ↔ _ => told
    exact plain fun i ⟨batch, _⟩ => ‹¬ _ = true› (told.mpr batch)

/-! ## Reserving and naming -/

variable {d aliases} in
theorem Stood.same {U its bad here here' named named' l} (h : Stood d aliases U its bad here named l)
    (a : ∀ i, (∃ j, i ≤ j ∧ here j) ↔ ∃ j, i ≤ j ∧ here' j) (b : ∀ i o, i < l.length → named i o → named' i o) :
    Stood d aliases U its bad here' named' l :=
  ⟨fun i it at_i => by
    obtain ⟨x, y, z⟩ := h.each i it at_i
    exact ⟨x, y, b i _ (List.getElem?_eq_some_iff.mp at_i).1 z⟩, h.beyond, fun i => (h.long i).trans (a i)⟩

variable {d aliases} in
theorem Stood.grow {U its bad here named l} (h : Stood d aliases U its bad here named l) (i : Nat)
    (fresh : ∀ k, l.length ≤ k → named k none) :
    Stood d aliases U its bad (fun k => here k ∨ k = i) named (l ++ List.replicate (i + 1 - l.length) blank) := by
  refine ⟨fun k x hx => ?_, fun k le => ?_, fun k => ?_⟩
  · rw [List.getElem?_append] at hx
    split at hx
    · exact h.each k x hx
    · rw [List.getElem?_replicate] at hx
      split at hx
      case isFalse => cases hx
      cases hx
      obtain ⟨none, fine⟩ := h.beyond k (by omega)
      rw [none]; exact ⟨⟨Each.nil, by simp [blank, alloc.vec.Vec.new]⟩, by simpa [blank] using fine, fresh k (by omega)⟩
  · simp only [List.length_append, List.length_replicate] at le
    exact h.beyond k (by omega)
  · have := h.long k
    simp only [List.length_append, List.length_replicate]
    constructor
    · intro lt
      by_cases old : k < l.length
      · obtain ⟨j, le, x⟩ := this.mp old; exact ⟨j, le, .inl x⟩
      · exact ⟨i, by omega, .inr rfl⟩
    · rintro ⟨j, le, x | rfl⟩
      · have := this.mpr ⟨j, le, x⟩; omega
      · omega

theorem reserve_any {U its bad here} (items : alloc.vec.Vec request.Item)
    (stood : Stood d aliases U its bad here (fun _ o => o = none) items.val) :
    ⦃⌜True⌝⦄ request.reserve_items m d items
    ⦃⇓? r => ⌜Stood d aliases U its bad (fun k => here k ∨ ∃ b, d.batch = some b ∧ k < count m d b.items.val) (fun _ o => o = none) r.val⌝⦄ := by
  have one := items_to_bind_any m d
  have two := ensure_any
  unfold request.reserve_items
  asks [one, two, sub_any]
  all_goals clear one two
  · exact stood.same (fun i => by simp [‹d.batch = none›]) fun _ _ _ h => h
  all_goals rename d.batch = some _ => at_
  · rename _ = _ ++ List.replicate _ _ => wider
    rename UScalar.val _ = count m d _ => all
    rename UScalar.val _ + 1 = _ => last
    rw [all] at last
    rw [wider]
    refine (stood.grow _ fun _ _ => rfl).same (fun i => ?_) fun _ _ _ h => h
    constructor
    · rintro ⟨j, le, x | rfl⟩
      · exact ⟨j, le, .inl x⟩
      · exact ⟨_, le, .inr ⟨_, at_, by omega⟩⟩
    · rintro ⟨j, le, x | ⟨b, own, lt⟩⟩
      · exact ⟨j, le, .inl x⟩
      · rw [at_] at own; cases own
        exact ⟨_, by omega, .inr rfl⟩
  · rename UScalar.val _ = count m d _ => all
    rename ¬ _ > _ => few
    have zero : ¬ 0 < UScalar.val _ := few
    rw [all] at zero
    refine stood.same (fun i => ?_) fun _ _ _ h => h
    constructor
    · rintro ⟨j, le, x⟩; exact ⟨j, le, .inl x⟩
    · rintro ⟨j, le, x | ⟨b, own, lt⟩⟩
      · exact ⟨j, le, x⟩
      · rw [at_] at own; cases own; omega

/-- The address an item's own name gives it. -/
def Names (b : descriptor.Binding) (i : Nat) (a : request.Address) : Prop :=
  match pathOf b.target with
  | none => Root a
  | some path => ∃ s ind, (names m d b (itemsOf b) i path.val).getLast? = some s ∧ Addressed aliases.val b s ind a

theorem item_address_any (b : descriptor.Binding) (regular : Regular b.patterns.val) (c : name.Text) (own : c.val = itemsOf b)
    (i : Std.Usize) : ⦃⌜True⌝⦄ request.item_address m d b c i aliases ⦃⇓? a => ⌜Names m d aliases b i.val a⌝⦄ := by
  have one := path_any
  have two := item_values_any m d b
  have three := fun p s => bind_one_any m b regular p s aliases
  unfold request.item_address
  asks [one, two, three, sub_any]
  all_goals clear one two three
  · rename none = _ => here
    rw [Names, ← here]; exact ⟨_, rfl, rfl⟩
  · rename some _ = pathOf _ => here
    rename List.map Slice.val _ = _ => values
    rename UScalar.val _ + 1 = _ => last
    rename alloc.vec.Vec name.Text => vs
    rename _ ∧ request.Check.reported _ = _ => made
    rename vs.val[_]? = some _ => picked
    have len : (alloc.vec.Vec.len vs).val = vs.val.length := Slice.len_val vs
    rw [Names, ← here]
    refine ⟨_, _, ?_, made.1.2.2.2⟩
    rw [← own, ← values, List.getLast?_map, List.getLast?_eq_getElem?, Nat.sub_eq_of_eq_add (last.trans len).symm, picked]
    rfl

theorem name_items_any {U its bad here} (b : descriptor.Binding) (regular : Regular b.patterns.val) (c : name.Text) (own : c.val = itemsOf b)
    (items : alloc.vec.Vec request.Item) (stood : Stood d aliases U its bad here (fun _ o => o = none) items.val) :
    ⦃⌜True⌝⦄ request.name_items m d b c items aliases
    ⦃⇓? r => ⌜Stood d aliases U its bad (fun k => here k ∨ k < count m d (itemsOf b))
      (fun k o => if k < count m d (itemsOf b) then ∃ a, o = some a ∧ Names m d aliases b k a else o = none) r.val⌝⦄ := by
  have one := items_to_bind_any m d
  have walk := fun (n : Std.Usize) (all : n.val = count m d c.val) => loop_partial
    (body := fun (s : alloc.vec.Vec request.Item × Std.Usize) => request.name_items_loop.body m d b c aliases n s.1 s.2)
    (fun s => s.2.val ≤ n.val ∧ Stood d aliases U its bad (fun k => here k ∨ k < s.2.val)
      (fun k o => if k < s.2.val then ∃ a, o = some a ∧ Names m d aliases b k a else o = none) s.1.val)
    (fun r => Stood d aliases U its bad (fun k => here k ∨ k < count m d (itemsOf b))
      (fun k o => if k < count m d (itemsOf b) then ∃ a, o = some a ∧ Names m d aliases b k a else o = none) r.val)
    (by
      rintro ⟨cur, i⟩ ⟨few, inv⟩
      dsimp only at few inv ⊢
      have two := item_address_any m d aliases b regular c own
      have three := ensure_any
      unfold request.name_items_loop.body request.name_item
      asks [two, three, index_mut_any]
      all_goals clear two three
      · rename Names m d aliases b _ _ => named
        rename _ = _ ++ List.replicate _ _ => wider
        rename _ ∧ ∀ y, _ = _ => edit
        rename UScalar.val _ = i.val + 1 => next
        have lt : i.val < n.val := ‹i < n›
        have grown := inv.grow i.val fun k le => by
          rw [if_neg fun lt => by have := (inv.long k).mpr ⟨k, Nat.le_refl _, .inr lt⟩; omega]
        rw [← wider] at grown
        obtain ⟨at_i, edit⟩ := edit
        rw [next, edit]
        refine ⟨lt, fun k x hx => ?_, fun k le => grown.beyond k (by simpa using le), fun k => ?_⟩
        · rw [List.getElem?_set] at hx
          by_cases e : i.val = k
          · subst e
            rw [if_pos rfl, if_pos (List.getElem?_eq_some_iff.mp at_i).1] at hx
            cases hx
            obtain ⟨x, y, _⟩ := grown.each _ _ at_i
            refine ⟨x, y, ?_⟩
            rw [if_pos (Nat.lt_succ_self _)]; exact ⟨_, rfl, named⟩
          · rw [if_neg e] at hx
            have : (k < i.val + 1) = (k < i.val) := propext (by omega)
            simp only [this]; exact grown.each k x hx
        · rw [List.length_set, grown.long k]
          have : ∀ j, (here j ∨ j < i.val) ∨ j = i.val ↔ here j ∨ j < i.val + 1 := fun j => by
            rw [or_assoc]; exact or_congr Iff.rfl (by omega)
          simp only [this]
      · have full : i.val = count m d (itemsOf b) := by have : ¬ i.val < n.val := ‹¬ i < n›; rw [← own, ← all]; omega
        exact full ▸ inv)
    (items, ⟨0, by decide⟩) ⟨Nat.zero_le _, stood.same (fun i => by simp) fun i o _ h => by simpa using h⟩
  unfold request.name_items request.name_items_loop
  asks [one, walk]
  exact id

theorem bind_addresses_any {U its bad here} (regular : ∀ b, addressed d = some b → Regular b.patterns.val)
    (items : alloc.vec.Vec request.Item) (stood : Stood d aliases U its bad here (fun _ o => o = none) items.val) :
    ⦃⌜True⌝⦄ request.bind_item_addresses m d items aliases
    ⦃⇓? r => ⌜Stood d aliases U its bad (fun k => here k ∨ ∃ b, addressed d = some b ∧ k < count m d (itemsOf b))
      (ItemAddress m d aliases.val) r.val⌝⦄ := by
  have plain : addressed d = none → Stood d aliases U its bad (fun k => here k ∨ ∃ b, addressed d = some b ∧ k < count m d (itemsOf b))
      (ItemAddress m d aliases.val) items.val := fun no =>
    stood.same (fun i => by simp [no]) fun i o _ h => by rw [ItemAddress, no]; exact h
  have found : ∀ a, d.address = some a → a.binding.per_item = true → ¬ d.requirements.val.isEmpty = true → addressed d = some a.binding :=
    fun a at_ per some_req => by rw [addressed, at_, Option.bind_some, if_pos ⟨per, fun h => some_req (List.isEmpty_iff.mpr h)⟩]
  have one := container_any
  have two := fun b (here : addressed d = some b) c own => name_items_any m d aliases b (regular b here) c own items stood
  unfold request.bind_item_addresses
  asks [one, two]
  all_goals clear one two
  · exact plain (by simp [addressed, ‹d.address = _›])
  · exact plain (by
      have : d.requirements.val = [] := List.isEmpty_iff.mp ‹_›
      simp [addressed, this])
  all_goals try have found := found _ ‹d.address = some _› ‹_› ‹_›
  · intro named
    refine named.same (fun i => ?_) fun i o _ h => by rw [ItemAddress, found]; exact h
    simp only [found, Option.some.injEq, exists_eq_left']
  · intro _; exact found
  · exact id
  · exact plain (by simp [addressed, ‹d.address = _›, ‹¬ _ = true›])

end AuthzProof.PlanSettled
