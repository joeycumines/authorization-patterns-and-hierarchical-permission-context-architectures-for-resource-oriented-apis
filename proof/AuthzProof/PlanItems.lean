module
public import AuthzProof.PlanValues

/-! The names and conditions the library reads for an item are those PlanRules gives it (§4.1, §4.3). -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
open scoped Classical

set_option linter.deprecated.syntax false

namespace AuthzProof.PlanItems
open Triple RequestTree PlanRules PlanPaths PlanValues

variable (m : request.Message) (d : descriptor.Method)

theorem same_text (a b : name.Text) : a = b ↔ a.val = b.val := ⟨fun h => h ▸ rfl, Slice.val_inj⟩

theorem contains_text_any (list : Slice name.Text) (t : name.Text) : ⦃⌜True⌝⦄ request.contains_text list t
    ⦃⇓? r => ⌜r = true ↔ ∃ x ∈ list.val, x.val = t.val⌝⦄ := by
  have walk := fun (iter : core.slice.iter.Iter name.Text) => loop_partial (body := fun i => request.contains_text_loop.body t i)
    (fun i => (∃ x ∈ i.remaining, x.val = t.val) ↔ ∃ x ∈ iter.remaining, x.val = t.val)
    (fun r => r = true ↔ ∃ x ∈ iter.remaining, x.val = t.val)
    (by
      intro i inv
      rw [← inv]
      unfold request.contains_text_loop.body
      reads
      all_goals first
        | (have e := GuardsStand.finished ‹_› ‹_›; rw [e]; simp; done)
        | (have e := GuardsStand.advanced ‹_› ‹_›; simp only [decide_eq_true_eq, same_text] at *; grind)
        | trace_state)
    iter Iff.rfl
  unfold request.contains_text request.contains_text_loop
  reads
  exact walk _ trivial

theorem or_empty_any (r : Std.Usize) (path : name.Text) : ⦃⌜True⌝⦄ request.row_string_or_empty m r path
    ⦃⇓? t => ⌜t.val = supplied m r path.val⌝⦄ := by
  have one := row_string_any m
  unfold request.row_string_or_empty
  reads [one] <;> simp_all [empty_bytes]

theorem standard_eq_any (a b : descriptor.Standard) : ⦃⌜True⌝⦄ descriptor.Standard.Insts.CoreCmpPartialEqStandard.eq a b
    ⦃⇓? r => ⌜r = true ↔ a = b⌝⦄ :=
  partial_iff.mpr fun _ _ e => by
    cases a <;> cases b <;> cases e <;> simp [descriptor.Standard.read_discriminant]

theorem is_standard_any (o : descriptor.Standard) : ⦃⌜True⌝⦄ descriptor.Method.is_standard d o ⦃⇓? r => ⌜r = true ↔ Standard d o⌝⦄ := by
  have one := standard_eq_any
  unfold descriptor.Method.is_standard
  reads [one] <;> simp_all [Standard]

theorem inherits_any (b : descriptor.Binding) : ⦃⌜True⌝⦄ request.inherits_parent d b ⦃⇓? r => ⌜r = true ↔ Inherits d b⌝⦄ := by
  have one := is_standard_any d
  unfold request.inherits_parent
  reads [one]
  all_goals try simp +zetaDelta only [core.option.Option.is_none] at *
  all_goals first
    | (simp_all [Inherits]; done)
    | (rename b.target = _ => target
       rename d.batch = some _ => batch
       rename _ ↔ Standard d _ => standard
       refine decide_eq_true_iff.trans ⟨fun h => ?_, ?_⟩
       · obtain ⟨p, parent⟩ := Option.ne_none_iff_exists'.mp (mt Option.isNone_iff_eq_none.mpr ‹¬ Option.isNone _ = true›)
         exact ⟨standard.mp (by assumption), ⟨_, p, batch, parent⟩, _, target, h⟩
       · rintro ⟨_, _, p, target', h⟩
         obtain rfl := descriptor.Target.Parent.inj (target'.symm.trans target)
         exact h)
    | (rename Option.isNone _ = true => bare
       refine ⟨fun h => (nomatch h), ?_⟩
       rintro ⟨_, ⟨x, p, batch, parent⟩, _⟩
       simp_all)
    | trace_state

theorem hoisted_any (path : name.Text) : ⦃⌜True⌝⦄ request.hoisted_field d path
    ⦃⇓? r => ⌜r.map Slice.val = hoisted d path.val⌝⦄ := by
  have one := per_item_container_any
  have two := item_field_any
  have three := first_segment_any
  have four := contains_text_any
  -- A path inside the batch's own items is hoisted exactly when its first name is.
  have inside : ∀ (b : descriptor.Batch) (items : name.Text), d.batch = some b → (Option.map Slice.val (some items) = container path.val) →
      b.items = items → ∀ first, first = (inner path.val items.val).takeWhile (fun b => decide (b ≠ GuardRules.Dot ∧ b ≠ Open)) →
      hoisted d path.val = if Utf8Valid first ∧ ∃ h ∈ b.hoisted.val, h.val = first then some (inner path.val items.val) else none := by
    intro b items batch at_ same first e
    rw [hoisted, ← at_]
    simp only [Option.map_some, Option.bind_some]
    congr 1
    refine propext ⟨?_, ?_⟩
    · rintro ⟨_, n, rfl, valid, b', batch', h⟩
      obtain rfl : b = b' := Option.some.inj (batch.symm.trans batch')
      exact e ▸ ⟨valid, h⟩
    · rintro ⟨valid, h⟩
      exact ⟨⟨b, batch, congrArg Slice.val same⟩, first, e, valid, b, batch, h⟩
  have outside : (∀ (b : descriptor.Batch) (items : name.Text), d.batch = some b → Option.map Slice.val (some items) = container path.val →
      b.items ≠ items) → hoisted d path.val = none := by
    intro h
    rw [hoisted]
    cases c : container path.val with
    | none => rfl
    | some items =>
      refine if_neg ?_
      rintro ⟨⟨b, batch, same⟩, _⟩
      exact h b b.items batch (by rw [c, ← same]; rfl) rfl
  unfold request.hoisted_field
  reads [one, two, three, four]
  · rw [outside]; · rfl
    intro b items _ at_
    exact nomatch (‹Option.map Slice.val none = container path.val›.trans at_.symm)
  · rw [outside (by simp_all)]; rfl
  · rw [outside]; · rfl
    rename d.batch = some _ => known
    rename _ = container path.val => found
    rintro b items batch at_ rfl
    obtain rfl := Option.some.inj (known.symm.trans batch)
    have e := Option.some.inj (at_.trans found.symm)
    have e := (same_text _ _).mpr e
    exact absurd e (by simpa using ‹(!decide _) = true›)
  all_goals
    rename d.batch = some _ => batch
    rename _ = container path.val => at_
    rw [inside _ _ batch at_ (Decidable.byContradiction fun h => ‹¬ (!_) = true› (by simp [h])) _ rfl]
  · rw [if_pos (by simp_all)]; simp_all
  · rw [if_neg (by simp_all)]; rfl
  · rw [if_neg (by simp_all)]; rfl

theorem parent_text_any : ⦃⌜True⌝⦄ request.top_parent_text m
    ⦃⇓? r => ⌜r.elim [] Slice.val = (fieldAt m top (utf8% "parent").bytes.val).elim [] text⌝⦄ := by
  have one := field_text_any
  unfold request.top_parent_text
  reads [one]
  all_goals
    rename m.rows.val[0]? = some _ => row
    rw [fieldAt, show m.rows.val[top.val]? = _ from row, Option.bind_some]
  · exact (congrArg (·.elim [] text) ‹none = _›)
  · intro told; rw [told]; exact (congrArg (·.elim [] text) ‹some _ = _›)

theorem top_is (b) : (⟨0, b⟩ : Std.Usize) = top := rfl
theorem empty_names : (alloc.vec.Vec.new name.Text).val = [] := rfl

set_option maxHeartbeats 8000000 in
theorem item_values_any (b : descriptor.Binding) (items : name.Text) (i : Std.Usize) (path : name.Text) :
    ⦃⌜True⌝⦄ request.item_values m d b items i path ⦃⇓? r => ⌜r.val.map Slice.val = names m d b items.val i.val path.val⌝⦄ := by
  have one := item_field_any
  have two := scalar_item_any m
  have three := item_row_any m
  have four := or_empty_any m
  have five := hoisted_any d
  have six := inherits_any d
  have seven := parent_text_any m
  unfold request.item_values
  reads [one, two, three, four, five, six, seven]
  all_goals try intro told
  all_goals clear one two three four five six seven
  all_goals simp only [decide_eq_true_eq, same_text, empty_bytes, Bool.not_eq_true', decide_eq_false_iff_not, Option.map_none, Option.map_some,
    eq_comm (a := (none : Option Bytes)), eq_comm (a := some (_ : Bytes)), Option.elim_none, Option.elim_some, eq_comm (a := ([] : Bytes)),
    List.isEmpty_iff, empty_names, List.nil_append, top_is] at *
  all_goals try rw [told]
  all_goals
    simp only [names, empty_bytes, List.map_cons, List.map_nil, List.map_append, List.nil_append]
    generalize mine : own m items.val i.val path.val = own_
    generalize above : (hoisted d path.val).elim [] (supplied m top) = above_
    simp only [own] at mine
    generalize (fieldAt m top (utf8% "parent").bytes.val).elim [] text = parent_ at *
  all_goals first
    | grind
    | (simp_all; done)
    | trace_state

set_option maxHeartbeats 2000000 in
theorem condition_active_any (path : name.Text) (i : Std.Usize) : ⦃⌜True⌝⦄ request.condition_active m d path i
    ⦃⇓? r => ⌜r = active m d (some path) i.val⌝⦄ := by
  have one := per_item_container_any
  have two := condition_true_any m
  have three := hoisted_any d
  have four := item_row_any m
  have five := item_field_any
  unfold request.condition_active
  reads [one, two, three, four, five]
  all_goals clear one two three four five
  all_goals try intro told
  all_goals simp +zetaDelta only [core.option.Option.is_none, Option.map_none, Option.map_some, eq_comm (a := (none : Option Bytes)),
    eq_comm (a := some (_ : Bytes)), eq_comm (a := (none : Option Std.Usize)), eq_comm (a := some (_ : Std.Usize))] at *
  all_goals simp only [active, Option.elim_some]
  all_goals first
    | (simp_all [top]; done)
    | grind [top]
    | (rename Option.map Slice.val _ = container path.val => at_
       have e := Option.isNone_iff_eq_none.mp ‹Option.isNone _ = true›
       rw [e] at at_
       rw [← at_]
       exact told)
    | (rename Option.map Slice.val _ = container path.val => at_
       obtain ⟨x, e⟩ := Option.ne_none_iff_exists'.mp (mt Option.isNone_iff_eq_none.mpr ‹¬ Option.isNone _ = true›)
       rw [e] at at_
       rw [← at_, ‹hoisted d path.val = some _›]
       rename _ = holds m _ _ => told
       rename _ = true => yes
       rw [told] at yes
       simp only [Option.map_some, Option.any_some]
       rw [show holds m top _ = true from yes, Bool.true_or])
    | trace_state

end AuthzProof.PlanItems
