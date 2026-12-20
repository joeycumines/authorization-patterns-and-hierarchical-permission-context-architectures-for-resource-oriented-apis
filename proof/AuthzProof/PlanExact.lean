module
public import AuthzProof.PlanSettled
public import AuthzProof.PlanMisfits

/-! **Binding a request gives the plan PlanRules describes**, for every descriptor, request and set of aliases (§§4.1 to 4.5). -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
open scoped Classical

set_option linter.deprecated.syntax false
set_option linter.deprecated false

namespace AuthzProof.PlanExact
open Triple RequestTree PlanRules PlanPaths PlanTexts PlanValues PlanItems PlanAddress PlanNames PlanPlaces PlanChecks PlanWrites PlanGuards
  PlanSettled PlanMisfits
open Alternation (Regular)

variable (m : request.Message) (d : descriptor.Method) (aliases : Slice alias.Alias)

/-- Every binding of a method writes its patterns as an interpreted descriptor does. -/
structure Patterned : Prop where
  requirements : ∀ r ∈ d.requirements.val, Regular r.binding.patterns.val
  writer : ∀ w, d.writer = some w → Regular w.binding.patterns.val
  address : ∀ a, d.address = some a → Regular a.binding.patterns.val
  parent : ∀ b p, d.batch = some b → b.parent = some p → Regular p.patterns.val

/-! ## Guards -/

theorem apply_any (regular : ∀ w, d.writer = some w → Regular w.binding.patterns.val) (op : alloc.vec.Vec request.Check)
    (l : alloc.vec.Vec request.Item) : ⦃⌜True⌝⦄ request.apply_writer m d op l aliases
    ⦃⇓? r => ⌜∃ t, Triggers m d t ∧ (r.1 = true ↔ Malformed m d t false 0) ∧ ∀ ws its bad here, Held aliases ws op.val →
      Stand aliases its bad here l.val → Held aliases (ws ++ guarded m d t false 0) r.2.1.val ∧
      Stand aliases (fun k => its k ++ guarded m d t true k) (fun k => bad k ∨ Malformed m d t true k)
        (fun k => here k ∨ guarded m d t true k ≠ [] ∨ Malformed m d t true k) r.2.2.val⌝⦄ := by
  cases own : d.writer with
  | none =>
    unfold request.apply_writer
    rw [own]
    refine partial_iff.mpr fun _ r e => ?_
    cases e
    refine ⟨fun _ => ⟨alloc.vec.Vec.new _, false⟩, fun w h => by simp [own] at h, by simp [Malformed, own], fun ws its bad here h s => ?_⟩
    simp only [guarded, Malformed, own]
    exact ⟨by simpa using h, s.same (by simp) (by simp) (by simp)⟩
  | some w =>
    refine partial_iff.mpr fun t r e => ?_
    obtain ⟨t, each, all, sums⟩ := of_ok (writes_any m d w aliases own (regular w own) op l) t e
    refine ⟨t, fun x h k lt => ?_, ?_, fun ws its bad here h s => ?_⟩
    · rw [own] at h; cases h; exact each k lt
    · simpa [Malformed, own] using all
    · obtain ⟨a, b⟩ := sums ws its bad here h s
      refine ⟨by simpa [guarded, own] using a, b.same (by simp [guarded, own]) (by simp [Malformed, own]) fun k => ?_⟩
      simp only [guarded, Malformed, own, Option.elim_some, Option.some.injEq, exists_eq_left']
      by_cases c : w.binding.per_item = true ∧ k < writes m d w
      · simp [c]
      · rw [if_neg c]
        have : ∀ P, ¬ (w.binding.per_item = true ∧ k < writes m d w ∧ P) := fun P h => c ⟨h.1, h.2.1⟩
        simp [this]

/-! ## The request's own parent and target -/

theorem direct_supplied {b : descriptor.Binding} {p c} (h : Checks aliases.val (direct m b p) c) :
    c.supplied.val = (pathOf b.target).elim [] (supplied m top ·.val) := by
  unfold direct at h
  split at h <;> simp_all [Checks]

theorem of_direct {w : Want} {c} (made : Checks aliases.val w c ∧ c.reported = w.permission.key) : Made d aliases.val False [w] [c] :=
  (Held.snoc (Held.nil aliases) made.1 made.2).made id

theorem direct_permission (b : descriptor.Binding) (p : descriptor.Permission) : (direct m b p).permission = p := by
  unfold direct; split <;> rfl

theorem only_root_any (ps : Slice domain.Pattern) : ⦃⌜True⌝⦄ descriptor.only_root ps ⦃⇓? r => ⌜r = true ↔ OnlyRoot ps.val⌝⦄ := by
  have walk := loop_partial (body := fun it => descriptor.only_root_loop.body ps it)
    (fun it => (∀ p ∈ it.remaining, p.atoms.val = []) ↔ ∀ p ∈ ps.val, p.atoms.val = [])
    (fun r => r = true ↔ OnlyRoot ps.val)
    (by
      intro it inv
      unfold descriptor.only_root_loop.body
      asks
      · have e := GuardsStand.finished ‹_› ‹_›
        rw [e] at inv
        have all := inv.mp fun p hp => absurd hp List.not_mem_nil
        simp only [OnlyRoot, ne_eq, List.isEmpty_iff, Bool.not_eq_true', ← Bool.not_eq_true]
        exact ⟨fun h => ⟨h, all⟩, fun h => h.1⟩
      · have e := GuardsStand.advanced ‹_› ‹_›
        rw [← inv, e]; simp_all
      · have e := GuardsStand.advanced ‹_› ‹_›
        rw [e] at inv
        simp_all [OnlyRoot])
    ⟨ps.val⟩ Iff.rfl
  exact walk

theorem batch_parent_any (regular : ∀ b p, d.batch = some b → b.parent = some p → Regular p.patterns.val) :
    ⦃⌜True⌝⦄ request.batch_parent m d aliases ⦃⇓? r => ⌜BatchParent m d aliases.val r⌝⦄ := by
  have one := fun b (own : ∃ x, d.batch = some x ∧ x.parent = some b) p =>
    collect_permission_any m b (own.elim fun x h => regular x b h.1 h.2) p aliases
  have two := only_root_any
  unfold request.batch_parent
  asks [one, two]
  all_goals clear one two
  · simp [BatchParent, ‹d.batch = none›]
  · simp [BatchParent, ‹d.batch = some _›, ‹_ = none›]
  · simp [BatchParent, ‹d.batch = some _›, ‹_ = some _›, List.isEmpty_iff.mp ‹_›]
  · exact ⟨_, ‹d.batch = some _›, ‹_›⟩
  all_goals
    rename d.batch = some _ => at_
    rename descriptor.Batch.parent _ = some _ => has
    rename d.requirements.val[0]? = some _ => first
    rename _ ∧ request.Check.reported _ = _ => made
    have said := direct_supplied m aliases made.1
    obtain ⟨rest, all⟩ : ∃ rest, d.requirements.val = _ :: rest := by
      cases h : d.requirements.val with
      | nil => simp [h] at first
      | cons x rest => rw [h] at first; cases first; exact ⟨rest, rfl⟩
    simp only [BatchParent, at_, has, all, Option.bind_some, ← said]
  · rename _ = true ↔ OnlyRoot _ => root
    rw [if_neg fun h => h.2 (root.mp ‹_›)]
    exact ⟨_, rfl, of_direct d aliases ⟨made.1, by rw [direct_permission]; exact made.2⟩⟩
  · rename _ = true ↔ OnlyRoot _ => root
    rw [if_pos ⟨of_decide_eq_true ‹_›, fun h => ‹¬ _ = true› (root.mpr h)⟩]
    trivial
  · rw [if_neg fun h => ‹¬ _ = true› (decide_eq_true h.1)]
    exact ⟨_, rfl, of_direct d aliases ⟨made.1, by rw [direct_permission]; exact made.2⟩⟩

theorem singular_target_any (regular : ∀ a, d.address = some a → Regular a.binding.patterns.val) :
    ⦃⌜True⌝⦄ request.singular_target m d aliases ⦃⇓? r => ⌜SingularTarget m d aliases.val r⌝⦄ := by
  have one := fun a (own : d.address = some a) p => collect_permission_any m a.binding (regular a own) p aliases
  unfold request.singular_target
  asks [one]
  all_goals clear one
  · simp [SingularTarget, ‹d.address = none›]
  · simp only [SingularTarget, ‹d.address = some _›]; split <;> simp_all
  · simp [SingularTarget, ‹d.address = some _›, List.isEmpty_iff.mp ‹_›]
  all_goals
    rename d.address = some _ => at_
    rename d.requirements.val[0]? = some _ => first
    rename _ ∧ request.Check.reported _ = _ => made
    obtain ⟨rest, all⟩ : ∃ rest, d.requirements.val = _ :: rest := by
      cases h : d.requirements.val with
      | nil => simp [h] at first
      | cons x rest => rw [h] at first; cases first; exact ⟨rest, rfl⟩
    simp only [SingularTarget, at_, all]
    rw [if_neg ‹_›]
    exact ⟨_, rfl, made.1⟩

theorem batch_partial_any : ⦃⌜True⌝⦄ request.batch_partial d m ⦃⇓? r => ⌜r = partly m d⌝⦄ := by
  have flagged : ∀ b, d.batch = some b → b.partial = .RequestSelected → partly m d = flag m (utf8% "return_partial_success").bytes.val :=
    fun b h k => by simp only [partly, h, Option.any_some, k]
  unfold request.batch_partial
  asks
  · simp [partly, ‹d.batch = none›]
  · simp [partly, ‹d.batch = some _›, ‹_ = descriptor.PartialSuccess.Never›]
  · simp [partly, ‹d.batch = some _›, ‹_ = descriptor.PartialSuccess.Always›]
  all_goals
    replace flagged := flagged _ ‹_› ‹_›
    rename _ = RequestPaths.named _ _ => found
    replace found : _ = RequestPaths.named _ (utf8% "return_partial_success").bytes.val := found
    generalize (utf8% "return_partial_success").bytes.val = n at found flagged
    rw [flagged]
    clear flagged
    by_value

/-! ## What §4.3 rejects -/

theorem misfits_addresses {parent : Option request.Check} {as bs : List request.Item}
    (same : ∀ k : Nat, as[k]?.map (·.address) = bs[k]?.map (·.address)) (i : Nat) :
    Misfits m d parent as i ↔ Misfits m d parent bs i := by
  have one : ∀ (k : Nat) (P : Option request.Address → Prop), (∃ it, as[k]? = some it ∧ P it.address) ↔ ∃ it, bs[k]? = some it ∧ P it.address := by
    intro k P
    have := same k
    cases ha : as[k]? <;> cases hb : bs[k]? <;> simp_all
  unfold Misfits
  refine exists_congr fun b => and_congr Iff.rfl (or_congr Iff.rfl (and_congr Iff.rfl ?_))
  rw [one i fun o => (∃ c, parent = some c ∧ Outside d c.address o) ∨
    ∃ (j : Nat) (other : request.Item), as[j]? = some other ∧ j ≠ i ∧ Collide m d b i j o other.address]
  refine exists_congr fun it => and_congr Iff.rfl (or_congr Iff.rfl (exists_congr fun j => ?_))
  rw [one j fun o => j ≠ i ∧ Collide m d b i j it.address o]

/-- The first `i` items are judged. -/
structure Judged (parent : Option request.Check) (part : Bool) (items : List request.Item) (was : Bool) (i : Nat)
    (cur : List request.Item) (bad : Bool) : Prop where
  row : ∀ k : Nat, cur[k]? = items[k]?.map fun x => if k < i ∧ Misfits m d parent items k then { x with invalid := true } else x
  said : bad = true ↔ was = true ∨ part = false ∧ ∃ (k : Nat) (x : request.Item), k < i ∧ cur[k]? = some x ∧ x.invalid = true

variable {m d} in
theorem Judged.addresses {parent part items was i cur bad} (h : Judged m d parent part items was i cur bad) (k : Nat) :
    cur[k]?.map (·.address) = items[k]?.map (·.address) := by
  rw [h.row k]
  cases items[k]? with
  | none => rfl
  | some x => simp only [Option.map_some]; split <;> rfl

variable {m d} in
theorem Judged.step {parent part items was} {i : Nat} {cur new : List request.Item} {bad bad' : Bool} {x y : request.Item}
    (h : Judged m d parent part items was i cur bad) (at_ : cur[i]? = some x)
    (edit : new = if Misfits m d parent items i then cur.set i { x with invalid := true } else cur) (now : new[i]? = some y)
    (says : bad' = true ↔ bad = true ∨ part = false ∧ y.invalid = true) : Judged m d parent part items was (i + 1) new bad' := by
  have lt := (List.getElem?_eq_some_iff.mp at_).1
  have others : ∀ k, k ≠ i → new[k]? = cur[k]? := fun k ne => by
    rw [edit]; split
    · rw [List.getElem?_set, if_neg (Ne.symm ne)]
    · rfl
  refine ⟨fun k => ?_, ?_⟩
  · by_cases e : k = i
    · subst e
      have was := h.row k
      rw [at_] at was
      obtain ⟨z, hz, same⟩ := Option.map_eq_some_iff.mp was.symm
      rw [if_neg fun h => Nat.lt_irrefl _ h.1] at same
      subst same
      rw [edit, hz, Option.map_some]
      by_cases c : Misfits m d parent items k
      · rw [if_pos c, if_pos ⟨Nat.lt_succ_self _, c⟩, List.getElem?_set, if_pos rfl, if_pos lt]
      · rw [if_neg c, if_neg fun h => c h.2, at_]
    · rw [others k e, h.row k]
      have : k < i + 1 ↔ k < i := by omega
      simp only [this]
  · rw [says, h.said, or_assoc]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro (⟨p, k, z, lt, hz, bad⟩ | ⟨p, bad⟩)
      · exact ⟨p, k, z, by omega, by rw [others k (by omega)]; exact hz, bad⟩
      · exact ⟨p, i, y, Nat.lt_succ_self _, now, bad⟩
    · rintro ⟨p, k, z, lt, hz, bad⟩
      by_cases e : k = i
      · subst e; rw [now] at hz; cases hz; exact .inr ⟨p, bad⟩
      · exact .inl ⟨p, k, z, by omega, by rw [← others k e]; exact hz, bad⟩

theorem judge_any (parent : Option request.Check) (part : Bool) (items : alloc.vec.Vec request.Item) (was : Bool) :
    ⦃⌜True⌝⦄ request.bind_message_with_aliases_loop1 d.rpc d.input d.disposition d.effect d.requirements d.address d.batch
      d.item_filter d.server_streaming d.writer m items was parent part ⟨0, by decide⟩
    ⦃⇓? r => ⌜Judged m d parent part items.val was items.val.length r.1.val r.2⌝⦄ := by
  refine loop_partial
    (body := fun (s : alloc.vec.Vec request.Item × Bool × Std.Usize) =>
      request.bind_message_with_aliases_loop1.body d.rpc d.input d.disposition d.effect d.requirements d.address d.batch
        d.item_filter d.server_streaming d.writer m parent part s.1 s.2.1 s.2.2)
    (fun s => s.2.2.val ≤ items.val.length ∧ Judged m d parent part items.val was s.2.2.val s.1.val s.2.1) _ ?_ (items, was, ⟨0, by decide⟩)
    ⟨Nat.zero_le _, fun k => by simp, by simp⟩
  rintro ⟨cur, bad, i⟩ ⟨few, inv⟩
  dsimp only at few inv ⊢
  have len : cur.val.length = items.val.length := by
    have : cur.val.map (·.address) = items.val.map (·.address) := List.ext_getElem? fun k => by
      rw [List.getElem?_map, List.getElem?_map]; exact inv.addresses k
    simpa using congrArg List.length this
  have one : ⦃⌜True⌝⦄ request.item_invalid m d parent (alloc.vec.Vec.deref cur) i
      ⦃⇓? r => ⌜∀ x, cur.val[i.val]? = some x → (r = true ↔ Misfits m d parent items.val i.val)⌝⦄ :=
    partial_iff.mpr fun t r e x at_ => (of_ok (misfit_any m d parent _ i x at_) t e).trans (misfits_addresses m d inv.addresses _)
  replace one : ⦃⌜True⌝⦄ request.item_invalid m ⟨d.rpc, d.input, d.disposition, d.effect, d.requirements, d.address, d.batch,
      d.item_filter, d.server_streaming, d.writer⟩ parent (alloc.vec.Vec.deref cur) i
      ⦃⇓? r => ⌜∀ x, cur.val[i.val]? = some x → (r = true ↔ Misfits m d parent items.val i.val)⌝⦄ := one
  unfold request.bind_message_with_aliases_loop1.body
  asks [one, index_mut_any]
  all_goals clear one
  all_goals try
    rename UScalar.val _ = i.val + 1 => next
    have lt : i.val < cur.val.length := ‹i < _›
    rw [next]
    refine ⟨by omega, ?_⟩
  all_goals try rename ∀ x, cur.val[i.val]? = some x → _ => told
  iterate 3
    · rename _ ∧ ∀ y, _ = _ => edit
      exact inv.step edit.1 ((edit.2 _).trans (if_pos ((told _ edit.1).mp ‹_›)).symm) ‹_› (by simp_all)
  iterate 3
    · rename cur.val[i.val]? = some _ => at_
      exact inv.step at_ (if_neg fun h => ‹¬ _ = true› ((told _ at_).mpr h)).symm at_ (by simp_all)
  · have ge : ¬ i.val < cur.val.length := ‹¬ i < _›
    have full : i.val = items.val.length := by omega
    exact full ▸ inv

/-! ## The whole plan -/

variable {m d aliases} in
/-- The stages, put together. -/
theorem assemble {p : request.Plan} {t : Nat → guards.Writes} {items kept : List request.Item} {was : Bool} (triggers : Triggers m d t)
    (operation : Made d aliases.val (Standard d .Update ∧ flag m allowMissing = true) (operationWants m d t) p.operation.val)
    (stood : Stood d aliases (Upserts m d) (itemWants m d t) (Malformed m d t true) (Present m d t) (ItemAddress m d aliases.val) items)
    (blank : p.blank.toList = if Empty m d then items.getLast?.toList else []) (keeps : kept = if Empty m d then items.dropLast else items)
    (judged : Judged m d p.parent p.partial kept was kept.length p.items.val p.invalid) (marked : was = true ↔ Malformed m d t false 0)
    (target : SingularTarget m d aliases.val p.target) (parent : BatchParent m d aliases.val p.parent)
    (partially : p.partial = partly m d) (allow : p.allow_missing = flag m allowMissing)
    (validate : p.validate_only = flag m (utf8% "validate_only").bytes.val) : Plans m d aliases.val p := by
  have within : ∀ (i : Nat) x, kept[i]? = some x → items[i]? = some x := fun i x h => by
    rw [keeps] at h
    split at h
    · rw [List.getElem?_dropLast] at h; split at h
      · exact h
      · cases h
    · exact h
  have rows : ∀ (i : Nat) it, p.items.val[i]? = some it → ∃ x, kept[i]? = some x ∧
      it = if Misfits m d p.parent kept i then { x with invalid := true } else x := fun i it h => by
    rw [judged.row i] at h
    obtain ⟨x, hx, same⟩ := Option.map_eq_some_iff.mp h
    have lt := (List.getElem?_eq_some_iff.mp hx).1
    exact ⟨x, hx, by rw [← same]; simp only [lt, true_and]⟩
  have long : kept.length = p.items.val.length := by
    have : p.items.val.map (·.address) = kept.map (·.address) := List.ext_getElem? fun k => by
      rw [List.getElem?_map, List.getElem?_map]; exact judged.addresses k
    simpa using (congrArg List.length this).symm
  refine ⟨⟨t, triggers, operation, ⟨items, ⟨stood.long, fun i it h => ⟨(stood.each i it h).1, (stood.each i it h).2.2⟩⟩, blank, ?_, ?_⟩, ?_, ?_⟩,
    target, parent, partially, allow, validate⟩
  · rw [← keeps]
    refine ⟨long, fun i x y hx hy => ?_⟩
    obtain ⟨z, hz, same⟩ := rows i y hy
    rw [hx] at hz; cases hz
    rw [same]; split <;> exact ⟨rfl, rfl⟩
  · intro b hb
    rw [hb] at blank
    split at blank
    · have last : items.getLast? = some b := by cases h : items.getLast? <;> simp_all
      rw [List.getLast?_eq_getElem?] at last
      exact (stood.each _ b last).2.1
    · simp at blank
  · intro i it h
    obtain ⟨x, hx, same⟩ := rows i it h
    rw [← misfits_addresses m d judged.addresses i] at same
    rw [← (stood.each i x (within i x hx)).2.1, same]
    split <;> simp_all
  · rw [judged.said, marked]
    refine or_congr Iff.rfl (and_congr Iff.rfl ⟨?_, ?_⟩)
    · rintro ⟨k, x, _, hx, bad⟩; exact ⟨x, List.mem_of_getElem? hx, bad⟩
    · rintro ⟨x, hx, bad⟩
      obtain ⟨k, lt, rfl⟩ := List.getElem_of_mem hx
      exact ⟨k, _, by omega, List.getElem?_eq_getElem lt, bad⟩

/-- The items, from the requirements' checks to their names. -/
theorem stages {t : Nat → guards.Writes} {l l1 l2 l3 l4 : alloc.vec.Vec request.Item}
    (first : Stand aliases (fun k => d.requirements.val.flatMap (ofItem m d k)) (fun _ => False)
      (fun k => ∃ r ∈ d.requirements.val, PlanChecks.Covers m d r k) l.val)
    (second : ∀ its bad here, Stand aliases its bad here l.val → Stand aliases (fun k => its k ++ guarded m d t true k)
      (fun k => bad k ∨ Malformed m d t true k) (fun k => here k ∨ guarded m d t true k ≠ [] ∨ Malformed m d t true k) l1.val)
    (third : ∀ its bad here, Stand aliases its bad here l1.val → Stood d aliases (Upserts m d) its bad here (fun _ o => o = none) l2.val)
    (fourth : ∀ its bad here, Stood d aliases (Upserts m d) its bad here (fun _ o => o = none) l2.val →
      Stood d aliases (Upserts m d) its bad (fun k => here k ∨ ∃ b, d.batch = some b ∧ k < count m d b.items.val) (fun _ o => o = none) l3.val)
    (fifth : ∀ its bad here, Stood d aliases (Upserts m d) its bad here (fun _ o => o = none) l3.val →
      Stood d aliases (Upserts m d) its bad (fun k => here k ∨ ∃ b, addressed d = some b ∧ k < count m d (itemsOf b))
        (ItemAddress m d aliases.val) l4.val) :
    Stood d aliases (Upserts m d) (itemWants m d t) (Malformed m d t true) (Present m d t) (ItemAddress m d aliases.val) l4.val := by
  have marks := (second _ _ _ first).same (its' := itemWants m d t) (bad' := Malformed m d t true) (fun _ => rfl) (by simp) (fun _ => Iff.rfl)
  refine (fifth _ _ _ (fourth _ _ _ (third _ _ _ marks))).same (fun i => ?_) fun _ _ _ h => h
  refine exists_congr fun j => and_congr Iff.rfl ?_
  simp only [Present, PlanChecks.Covers, or_assoc]

/-- **Every plan is the one the contract describes.** -/
theorem bind_message_any (fit : Patterned d) : ⦃⌜True⌝⦄ request.bind_message_with_aliases d m aliases
    ⦃⇓? p => ⌜Plans m d aliases.val p⌝⦄ := by
  have one := requirements_any m d aliases fit.requirements
  have two := apply_any m d aliases fit.writer
  have three := is_standard_any d
  have four := report_update_any d
  have five : ∀ items, ⦃⌜True⌝⦄ request.report_item_updates m d items ⦃⇓? r => ⌜∀ its bad here, Stand aliases its bad here items.val →
      Stood d aliases (Upserts m d) its bad here (fun _ o => o = none) r.val⌝⦄ := fun items =>
    partial_iff.mpr fun t r e its bad here h => of_ok (report_items_any m d aliases items h) t e
  have six : ∀ items, ⦃⌜True⌝⦄ request.reserve_items m d items ⦃⇓? r => ⌜∀ its bad here,
      Stood d aliases (Upserts m d) its bad here (fun _ o => o = none) items.val → Stood d aliases (Upserts m d) its bad
        (fun k => here k ∨ ∃ b, d.batch = some b ∧ k < count m d b.items.val) (fun _ o => o = none) r.val⌝⦄ := fun items =>
    partial_iff.mpr fun t r e its bad here h => of_ok (reserve_any m d aliases items h) t e
  have seven : ∀ items, ⦃⌜True⌝⦄ request.bind_item_addresses m d items aliases ⦃⇓? r => ⌜∀ its bad here,
      Stood d aliases (Upserts m d) its bad here (fun _ o => o = none) items.val → Stood d aliases (Upserts m d) its bad
        (fun k => here k ∨ ∃ b, addressed d = some b ∧ k < count m d (itemsOf b)) (ItemAddress m d aliases.val) r.val⌝⦄ := fun items =>
    partial_iff.mpr fun t r e its bad here h => of_ok (bind_addresses_any m d aliases (fun b own => by
      unfold addressed at own
      obtain ⟨a, at_, own⟩ := Option.bind_eq_some_iff.mp own
      split at own <;> cases own
      exact fit.address a at_) items h) t e
  have eight := is_empty_batch_any m d
  have nine := batch_parent_any m d aliases fit.parent
  have ten := batch_partial_any m d
  have eleven := judge_any m d
  have twelve := singular_target_any m d aliases fit.address
  have flags := flag_any m
  clear fit
  have eta : (⟨d.rpc, d.input, d.disposition, d.effect, d.requirements, d.address, d.batch, d.item_filter, d.server_streaming,
    d.writer⟩ : descriptor.Method) = d := rfl
  refine partial_iff.mpr fun _ p e => ?_
  unfold request.bind_message_with_aliases at e
  cases start : request.bind_message_with_aliases_loop0 d m aliases (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) ⟨0, by decide⟩ with
  | ok out =>
    obtain ⟨op, l, rfl, held, stand⟩ := of_ok one trivial start
    rw [start] at e
    simp only [bind_ok, eta] at e
    refine of_ok (P := True) (Q := fun p => Plans m d aliases.val p) ?_ trivial e
    clear e start one
    asks [two, three, four, five, six, seven, eight, nine, ten, eleven, twelve, flags]
    all_goals clear two three four five six seven eight nine ten eleven twelve flags
    all_goals
      rename_i parent is_parent part is_part ruled judged target is_target allowing allow validating validate
      rename ∃ t, Triggers m d t ∧ _ => wrote
      rename _ = true ↔ PlanRules.Empty m d => bare
      obtain ⟨t, triggers, marked, both⟩ := wrote
      have checked := (both _ _ _ _ held stand).1
      have stood := stages m d aliases stand (fun its bad here h => (both _ its bad here held h).2) (by assumption) (by assumption)
        (by assumption)
      refine assemble triggers ?_ stood ?_ ?_ judged marked is_target is_parent is_part allow validate
      all_goals clear allow validate both
    all_goals first
      | (rename _ ∧ _ = List.dropLast _ => popped
         first
         | (rw [if_pos (bare.mp (by assumption))]; exact popped.2)
         | (rw [if_pos (bare.mp (by assumption))]; exact congrArg _ popped.1))
      | (rw [if_neg fun h => absurd (bare.mpr h) (by assumption)]; done)
      | (rw [if_neg fun h => absurd (bare.mpr h) (by assumption)]; rfl)
      | (rename _ = settled d _ => told
         rename _ = true ↔ Standard d .Update => update
         show Made d aliases.val _ _ (Slice.val _)
         rw [told]
         refine checked.settles ⟨update.mp (by assumption), ?_⟩
         have this : ∀ r, r = flag m allowMissing → r = true → flag m allowMissing = true := fun _ h y => h ▸ y
         exact this _ (by assumption) (by assumption))
      | (rename _ = true ↔ Standard d .Update => update
         exact checked.made fun h => absurd (update.mpr h.1) (by assumption))
      | (have this : ∀ r, r = flag m allowMissing → ¬ r = true → ¬ flag m allowMissing = true := fun _ h y => h ▸ y
         exact checked.made fun h => this _ (by assumption) (by assumption) h.2)
  | _ => rw [start] at e; cases e

end AuthzProof.PlanExact
