module
public import AuthzProof.PlanWrites
public import AuthzProof.PlanPlaces
public import AuthzProof.PlanAddress

/-! An item is refused beside its batch exactly where PlanRules says it misfits (§4.3). -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
open scoped Classical

set_option linter.deprecated.syntax false
set_option linter.deprecated false

namespace AuthzProof.PlanMisfits
open Triple RequestTree PlanRules PlanPaths PlanValues PlanItems PlanWrites PlanPlaces
open RequestPaths (named children child)
open Hierarchy (Binds above)

variable (m : request.Message) (d : descriptor.Method) (b : descriptor.Batch)

/-! ## Values -/

theorem equal_any (x y : Slice Std.U8) : ⦃⌜True⌝⦄ name.equal x y ⦃⇓? r => ⌜r = true ↔ x.val = y.val⌝⦄ := by
  have same : ∀ a b : Slice Std.U8, (decide (a = b) = true) ↔ a.val = b.val := fun a b => by
    rw [decide_eq_true_iff]; exact ⟨fun h => h ▸ rfl, Slice.val_inj⟩
  have := Triple.text_eq_spec x y (Q := ⇓? r => ⌜r = true ↔ x.val = y.val⌝)
  exact fun _ => this (same x y)

theorem same_value_any (x y : request.Value) : ⦃⌜True⌝⦄ request.same_value x y ⦃⇓? r => ⌜r = true ↔ Same x y⌝⦄ := by
  have one := equal_any
  unfold request.same_value
  reads [one] <;> simp_all [Same]

/-- A loop that stops at the first position that fails decides whether every position passes. -/
theorem every_position {f : Std.Usize → Result (ControlFlow Std.Usize Bool)} {n : Nat} (P : Nat → Prop)
    (step : ∀ i : Std.Usize, ⦃⌜True⌝⦄ f i ⦃⇓? flow => ⌜match flow with
      | .cont j => i.val < n ∧ P i.val ∧ j.val = i.val + 1
      | .done r => if i.val < n then r = false ∧ ¬ P i.val else r = true⌝⦄) :
    ⦃⌜True⌝⦄ loop f ⟨0, by decide⟩ ⦃⇓? r => ⌜r = true ↔ ∀ i < n, P i⌝⦄ := by
  refine loop_partial (fun i => ∀ k < i.val, P k) _ (fun i inv => ?_) _ (fun _ h => absurd h (Nat.not_lt_zero _))
  refine partial_iff.mpr fun t flow e => ?_
  have told := of_ok (step i) t e
  cases flow with
  | cont j =>
    obtain ⟨_, here, next⟩ := told
    intro k lt
    rw [next] at lt
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
    · exact inv k lt
    · exact here
  | done r =>
    dsimp only at told ⊢
    split at told
    · rename_i lt
      exact ⟨fun h => by simp [told.1] at h, fun h => absurd (h _ lt) told.2⟩
    · exact ⟨fun _ k lt => inv k (by omega), fun _ => told⟩

theorem same_values_any (xs ys : Slice request.Value) : ⦃⌜True⌝⦄ request.same_values xs ys ⦃⇓? r => ⌜r = true ↔ Each Same xs.val ys.val⌝⦄ := by
  have one := same_value_any
  have walk := fun (len : xs.val.length = ys.val.length) => every_position (f := fun i => request.same_values_loop.body xs ys i)
    (n := xs.val.length) (fun i => ∀ x y, xs.val[i]? = some x → ys.val[i]? = some y → Same x y) (by
      intro i
      unfold request.same_values_loop.body
      reads [one]
      all_goals clear one
      all_goals try have lt : i.val < xs.val.length := ‹i < _›
      all_goals try have ge : ¬ i.val < xs.val.length := ‹¬ i < _›
      · exact ⟨lt, fun x y hx hy => by simp_all, ‹_›⟩
      · rw [if_pos lt]
        exact ⟨trivial, fun h => ‹¬ _ = true› (Iff.mpr ‹_› (h _ _ ‹_› ‹_›))⟩
      · rw [if_neg ge]; trivial)
  have len : ∀ a b : Std.Usize, (a != b) = true ↔ a.val ≠ b.val := fun a b => by
    rw [bne_iff_ne]; exact not_congr ⟨fun h => h ▸ rfl, UScalar.val_inj⟩
  have walk : ¬ (alloc.vec.Vec.len xs != alloc.vec.Vec.len ys) = true → ⦃⌜True⌝⦄ request.same_values_loop xs ys ⟨0, by decide⟩
      ⦃⇓? r => ⌜r = true ↔ Each Same xs.val ys.val⌝⦄ := fun same => by
    have same : xs.val.length = ys.val.length := Classical.byContradiction fun h => same ((len _ _).mpr h)
    refine partial_iff.mpr fun t r e => (of_ok (walk same) t e).trans ⟨fun h => ⟨same, fun i x y hx hy => ?_⟩, fun h i _ => h.2 i⟩
    exact h i (List.getElem?_eq_some_iff.mp hx).1 x y hx hy
  unfold request.same_values
  reads [walk]
  · exact ⟨fun h => by simp at h, fun h => absurd h.1 ((len _ _).mp ‹_›)⟩

theorem all_texts_any (xs ys : Slice name.Text) : ⦃⌜True⌝⦄ request.all_texts_in xs ys
    ⦃⇓? r => ⌜r = true ↔ ∀ p ∈ xs.val.map Slice.val, p ∈ ys.val.map Slice.val⌝⦄ := by
  have one := contains_text_any
  have walk := every_position (f := fun i => request.all_texts_in_loop.body xs ys i)
    (n := xs.val.length) (fun i => ∀ x, xs.val[i]? = some x → ∃ y ∈ ys.val, y.val = x.val) (by
      intro i
      unfold request.all_texts_in_loop.body
      reads [one]
      all_goals clear one
      all_goals try have lt : i.val < xs.val.length := ‹i < _›
      all_goals try have ge : ¬ i.val < xs.val.length := ‹¬ i < _›
      · exact ⟨lt, fun x hx => by simp_all, ‹_›⟩
      · rw [if_pos lt]
        exact ⟨trivial, fun h => ‹¬ _ = true› (Iff.mpr ‹_› (h _ ‹_›))⟩
      · rw [if_neg ge]; trivial)
  refine partial_iff.mpr fun t r e => (of_ok walk t e).trans ?_
  constructor
  · intro h p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨y, hy, same⟩ := h i lt _ (List.getElem?_eq_getElem lt)
    exact List.mem_map.mpr ⟨y, hy, same⟩
  · intro h i _ x hx
    exact List.mem_map.mp (h _ (List.mem_map.mpr ⟨x, List.mem_of_getElem? hx, rfl⟩))

theorem agree_any (x y : request.Field) : ⦃⌜True⌝⦄ request.hoisted_values_agree m x y ⦃⇓? r => ⌜r = true ↔ Agree m x y⌝⦄ := by
  have one := mask_any m
  have two := same_values_any
  have three := all_texts_any
  unfold request.hoisted_values_agree request.masks_agree Agree
  reads [one, two, three]
  all_goals clear one two three
  all_goals rename Option.map PlanWrites.texts _ = mask m x => left
  all_goals rename Option.map PlanWrites.texts _ = mask m y => right
  all_goals
    subst_vars
    rw [← left, ← right]
  · exact id
  · exact id
  · rename _ = true ↔ _ => told
    intro back
    have on := told.mp rfl
    exact back.trans ⟨fun h p => ⟨fun a => on p a, fun a => h p a⟩, fun h p a => (h p).mpr a⟩
  · rename _ = true ↔ _ => told
    exact ⟨fun h => by simp at h, fun h => absurd (told.mpr fun p a => (h p).mp a) ‹_›⟩

theorem conflict_any (i : Std.Usize) : ⦃⌜True⌝⦄ request.hoisted_conflict m b i ⦃⇓? r => ⌜r = true ↔ Conflicts m b i.val⌝⦄ := by
  have one := item_row_any m
  have two := agree_any m
  let bad : Std.Usize → name.Text → Prop := fun row n => ∃ x y, fieldAt m top n.val = some x ∧ fieldAt m row n.val = some y ∧
    x.populated = true ∧ y.populated = true ∧ ¬ Agree m x y
  have walk := fun (row : Std.Usize) => loop_partial (body := fun it => request.hoisted_conflict_loop.body m row it)
    (fun it => (∃ n ∈ it.remaining, bad row n) ↔ ∃ n ∈ b.hoisted.val, bad row n)
    (fun r => r = true ↔ ∃ n ∈ b.hoisted.val, bad row n)
    (by
      intro it inv
      rw [← inv]
      unfold request.hoisted_conflict_loop.body
      reads [two]
      all_goals clear two one
      · have e := GuardsStand.finished ‹_› ‹_›
        rw [e]; simp
      all_goals
        have e := GuardsStand.advanced ‹_› ‹_›
        rename m.rows.val[0]? = some _ => first
        have above : ∀ n, fieldAt m top n = named _ n := fun n => by rw [fieldAt, show m.rows.val[top.val]? = some _ from first, Option.bind_some]
        try
          rename m.rows.val[row.val]? = some _ => second
          have own : ∀ n, fieldAt m row n = named _ n := fun n => by rw [fieldAt, second, Option.bind_some]
        clear inv
        simp only [e, List.mem_cons, exists_eq_or_imp]
        first
        | (rename _ = true ↔ Agree m _ _ => told
           refine ⟨fun _ => .inl ⟨_, _, ?_, ?_, ?_, ?_, fun h => ‹¬ _ = true› (told.mpr h)⟩, fun _ => trivial⟩
           · rw [above]; exact Eq.symm ‹_›
           · rw [own]; exact Eq.symm ‹_›
           · assumption
           · assumption)
        | (refine (or_iff_right ?_).symm
           rintro ⟨x, y, hx, hy, px, py, differ⟩
           rw [above] at hx
           try rw [own] at hy
           simp_all))
    ⟨b.hoisted.val⟩ Iff.rfl
  unfold request.hoisted_conflict request.hoisted_conflict_loop
  simp only [core.slice.iter.iter_eq_ok, alloc.vec.Vec.deref_eq, bind_ok]
  reads [one, walk]
  all_goals clear one two walk
  · simp [Conflicts, ← ‹none = itemRow m _ _›]
  · intro told; rw [told, Conflicts, ← ‹some _ = itemRow m _ _›]; simp [bad]

/-! ## Parents -/

theorem name_eq_any (x y : name.Name) : ⦃⌜True⌝⦄ name.Name.Insts.CoreCmpPartialEqName.eq x y ⦃⇓? r => ⌜r = true ↔ x.segments.val = y.segments.val⌝⦄ := by
  reads <;> simp_all

/-- Beside a named item, the parent alone decides. -/
theorem outside_of {parent : request.Address} {o : Option request.Address} {n p : name.Name} (named : o = some (.Concrete n))
    (up : if Standard d .BatchCreate then p.segments.val = n.segments.val else p.segments.val = above n.segments.val) :
    Outside d parent o ↔ parent = .Unbound ∨ ¬ match parent with
      | .Concrete t => p.segments.val = t.segments.val
      | .Wildcard q => Binds q p
      | _ => False := by
  subst named
  constructor
  · rintro (h | ⟨k, q, e, same, no⟩)
    · exact .inl h
    · cases e
      have : q.segments.val = p.segments.val := by split at up <;> simp_all
      have : q = p := by cases q; cases p; simp_all; exact Slice.val_inj this
      exact .inr (this ▸ no)
  · rintro (h | h)
    · exact .inl h
    · exact .inr ⟨n, p, rfl, up, h⟩

theorem outside_any (parent : request.Address) (it : request.Item) : ⦃⌜True⌝⦄ request.outside_parent d parent it
    ⦃⇓? r => ⌜r = true ↔ Outside d parent it.address⌝⦄ := by
  have one := name_eq_any
  have two := binds_any
  have three := is_standard_any d
  have up : ∀ n, ⦃⌜True⌝⦄ name.Name.parent n ⦃⇓? q => ⌜q.segments.val = above n.segments.val⌝⦄ := fun n =>
    partial_iff.mpr fun _ _ e => by rw [nameParent] at e; cases e; rfl
  have four : ∀ n, ⦃⌜True⌝⦄ request.direct_parent d n ⦃⇓? p => ⌜if Standard d .BatchCreate then p.segments.val = n.segments.val
      else p.segments.val = above n.segments.val⌝⦄ := by
    intro n
    unfold request.direct_parent
    mvcgen [-RequestAddress.parent_spec, three, up] <;> simp_all
  have five : ∀ (p : request.Address) (n : name.Name), ⦃⌜True⌝⦄ request.holds_item p n ⦃⇓? r => ⌜r = true ↔ match p with
      | .Concrete t => n.segments.val = t.segments.val
      | .Wildcard q => Binds q n
      | _ => False⌝⦄ := by
    intro p n
    unfold request.holds_item
    reads [one, two] <;> simp_all
  unfold request.outside_parent request.Address.is_unbound
  reads [four, five]
  all_goals clear one two three up four five
  all_goals subst_vars
  all_goals try rename if Standard d .BatchCreate then _ else _ => above
  all_goals first
    | (rw [outside_of d ‹it.address = _› above]; cases ‹Bool› <;> simp_all; done)
    | (simp_all [Outside]; done)

/-! ## Duplicates -/

theorem chosen_any (i : Std.Usize) : ⦃⌜True⌝⦄ request.chosen_id m b i ⦃⇓? t => ⌜t.val = chosen m b i.val⌝⦄ := by
  have one := item_row_any m
  have two := or_empty_any m
  unfold request.chosen_id
  reads [one, two]
  · simp_all [chosen, empty_bytes]
  · rename none = _ => none_here
    simp [chosen, empty_bytes, ‹b.item_id = _›, ← none_here]
  · rename some _ = _ => found
    intro told
    simp [told, chosen, ‹b.item_id = _›, ← found]

theorem same_resource_any (items : Slice request.Item) (i j : Std.Usize) : ⦃⌜True⌝⦄ request.same_resource m d b items i j
    ⦃⇓? r => ⌜∀ x y, items.val[i.val]? = some x → items.val[j.val]? = some y → (r = true ↔ Collide m d b i.val j.val x.address y.address)⌝⦄ := by
  have one := chosen_any m b
  have two := name_eq_any
  have three := is_standard_any d
  unfold request.same_resource
  reads [one, two, three]
  all_goals clear one two three
  all_goals intros
  all_goals try have apart : ∀ a b : name.Text, ¬ a = b → a.val ≠ b.val := fun _ _ no h => no (Slice.val_inj h)
  all_goals try simp_all [Collide]
  rename ¬ (_ : name.Text) = _ => no
  have no := apart _ _ no
  intro same
  simp_all

theorem duplicate_any (items : Slice request.Item) (i : Std.Usize) (it : request.Item) (here : items.val[i.val]? = some it) :
    ⦃⌜True⌝⦄ request.is_duplicate m d b items i
    ⦃⇓? r => ⌜r = true ↔ ∃ (j : Nat) (other : request.Item), items.val[j]? = some other ∧ j ≠ i.val ∧ Collide m d b i.val j it.address other.address⌝⦄ := by
  have one := same_resource_any m d b items i
  refine loop_partial (body := fun j => request.is_duplicate_loop.body m d b items i j)
    (fun j => ∀ (k : Nat) other, k < j.val → items.val[k]? = some other → k ≠ i.val → ¬ Collide m d b i.val k it.address other.address) _ ?_ _
    (fun _ _ h => absurd h (Nat.not_lt_zero _))
  intro j inv
  unfold request.is_duplicate_loop.body
  reads [one]
  all_goals clear one
  · have lt : j.val < items.val.length := ‹j < _›
    have apart : j.val ≠ i.val := fun h => (bne_iff_ne.mp ‹(j != i) = true›) (UScalar.val_inj h)
    rename ∀ x y : request.Item, _ → _ → _ => told
    have told := told it _ here (List.getElem?_eq_getElem lt)
    exact ⟨fun _ => ⟨j.val, _, List.getElem?_eq_getElem lt, apart, told.mp ‹_›⟩, fun _ => trivial⟩
  · rename UScalar.val _ = j.val + 1 => next
    rename ∀ x y : request.Item, _ → _ → _ => told
    intro k other lt at_k apart
    rw [next] at lt
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
    · exact inv k other lt at_k apart
    · exact fun c => ‹¬ _ = true› ((told it other here at_k).mpr c)
  · rename UScalar.val _ = j.val + 1 => next
    have same : j = i := by simpa using ‹¬ (j != i) = true›
    intro k other lt at_k apart
    rw [next] at lt
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
    · exact inv k other lt at_k apart
    · exact absurd (congrArg _ same) apart
  · have ge : ¬ j.val < items.val.length := ‹¬ j < _›
    refine ⟨fun h => by simp at h, ?_⟩
    rintro ⟨k, other, at_k, apart, c⟩
    have := (List.getElem?_eq_some_iff.mp at_k).1
    exact absurd c (inv k other (by omega) at_k apart)

/-- **Misfits.** Both directions, for an item in the batch. -/
theorem misfit_any (parent : Option request.Check) (items : Slice request.Item) (i : Std.Usize) (it : request.Item)
    (here : items.val[i.val]? = some it) : ⦃⌜True⌝⦄ request.item_invalid m d parent items i
    ⦃⇓? r => ⌜r = true ↔ Misfits m d parent items.val i.val⌝⦄ := by
  have one := fun b => conflict_any m b i
  have two := fun p => outside_any d p
  have three := fun b => duplicate_any m d b items i it here
  have all : ∀ b, d.batch = some b → (Misfits m d parent items.val i.val ↔ Conflicts m b i.val ∨ d.address.isSome = true ∧
      ((∃ c, parent = some c ∧ Outside d c.address it.address) ∨
        ∃ (j : Nat) (other : request.Item), items.val[j]? = some other ∧ j ≠ i.val ∧ Collide m d b i.val j it.address other.address)) := by
    intro b own
    simp only [Misfits, own, here, Option.some.injEq, exists_eq_left']
  unfold request.item_invalid
  reads [one, two, three]
  all_goals clear one two three
  · simp [Misfits, ‹d.batch = none›]
  all_goals
    subst_vars
    rw [all _ ‹d.batch = some _›]
    clear all
  · simp_all
  · have none_here : d.address.isSome = false := by
      have k : core.option.Option.is_none d.address = true := ‹_›
      cases h : d.address <;> rw [h] at k <;> first | rfl | cases k
    simp_all
  all_goals
    have some_here : d.address.isSome = true := by
      have k : ¬ core.option.Option.is_none d.address = true := ‹_›
      cases h : d.address <;> rw [h] at k <;> first | rfl | exact absurd rfl k
    simp_all

end AuthzProof.PlanMisfits
