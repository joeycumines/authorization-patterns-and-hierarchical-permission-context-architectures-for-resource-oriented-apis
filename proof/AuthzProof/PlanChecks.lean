module
public import AuthzProof.PlanAddress

/-! The checks collected for the operation and for each item are those PlanRules wants, in its order (§§4.1 to 4.3).

    Collection edits one growing list of items, so each law says what an edit adds to what every item already holds. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
open scoped Classical

set_option linter.deprecated.syntax false
set_option linter.deprecated false

namespace AuthzProof.PlanChecks
open Triple RequestTree PlanRules PlanPaths PlanTexts PlanValues PlanItems PlanAddress PlanNames PlanPlaces
open Alternation (Regular)
open Answer (take_more)

variable (m : request.Message) (d : descriptor.Method) (aliases : Slice alias.Alias)

/-- Checks made as wanted, each still reporting its own permission. -/
def Held (ws : List Want) (cs : List request.Check) : Prop :=
  Each (Checks aliases.val) ws cs ∧ ∀ c ∈ cs, c.reported = c.permission.key

variable {aliases} in
theorem Held.snoc {ws cs w c} (h : Held aliases ws cs) (made : Checks aliases.val w c) (told : c.reported = w.permission.key) :
    Held aliases (ws ++ [w]) (cs ++ [c]) := by
  refine ⟨Each.snoc h.1 made, fun x hx => ?_⟩
  rcases List.mem_append.mp hx with hx | hx
  · exact h.2 x hx
  · cases List.mem_singleton.mp hx; rw [told, made.1]

theorem Held.nil : Held aliases [] [] := ⟨Each.nil, by simp⟩

/-- What the items hold: the checks wanted of each, which are malformed, and which are spoken of. -/
structure Stand (its : Nat → List Want) (bad here : Nat → Prop) (l : List request.Item) : Prop where
  each : ∀ (i : Nat) it, l[i]? = some it → Held aliases (its i) it.checks.val ∧ (it.invalid = true ↔ bad i) ∧ it.address = none
  beyond : ∀ i, l.length ≤ i → its i = [] ∧ ¬ bad i
  long : ∀ i, i < l.length ↔ ∃ j, i ≤ j ∧ here j

variable {aliases}

theorem Stand.start : Stand aliases (fun _ => []) (fun _ => False) (fun _ => False) [] :=
  ⟨by simp, by simp, by simp⟩

theorem Stand.same {its its' bad bad' here here' l} (h : Stand aliases its bad here l) (a : ∀ i, its i = its' i) (b : ∀ i, bad i ↔ bad' i)
    (c : ∀ i, here i ↔ here' i) : Stand aliases its' bad' here' l := by
  obtain rfl : its = its' := funext a
  obtain rfl : bad = bad' := funext fun i => propext (b i)
  obtain rfl : here = here' := funext fun i => propext (c i)
  exact h

theorem Stand.inside {its bad here l i} (h : Stand aliases its bad here l) (x : here i) : i < l.length := (h.long i).mpr ⟨i, Nat.le_refl _, x⟩

/-- One item changes: it gains checks, or is marked. -/
theorem Stand.set {its bad here l} {i : Nat} {it new : request.Item} {ws : List Want} {b : Prop} (h : Stand aliases its bad here l)
    (at_ : l[i]? = some it) (checks : Held aliases (its i ++ ws) new.checks.val) (mark : new.invalid = true ↔ bad i ∨ b)
    (address : new.address = none) :
    Stand aliases (fun k => if k = i then its k ++ ws else its k) (fun k => bad k ∨ k = i ∧ b) here (l.set i new) := by
  have lt := (List.getElem?_eq_some_iff.mp at_).1
  refine ⟨fun k x hx => ?_, fun k le => ?_, fun k => by rw [List.length_set]; exact h.long k⟩
  · rw [List.getElem?_set] at hx
    by_cases e : k = i
    · subst e
      rw [if_pos rfl, if_pos lt] at hx; cases hx
      rw [if_pos rfl]; exact ⟨checks, by simpa using mark, address⟩
    · rw [if_neg (Ne.symm e)] at hx
      rw [if_neg e]; simpa [e] using h.each k x hx
  · rw [List.length_set] at le
    have ne : k ≠ i := by omega
    simpa [ne] using h.beyond k le

/-- An item gains one check. -/
theorem Stand.gain {its bad here} {l l' : alloc.vec.Vec request.Item} {i : Nat} {it : request.Item} {v : alloc.vec.Vec request.Check} {w c}
    (h : Stand aliases its bad here l.val) (at_ : l.val[i]? = some it) (grown : v.val = it.checks.val ++ [c]) (made : Checks aliases.val w c)
    (told : c.reported = w.permission.key) (put : l'.val = l.val.set i { it with checks := v }) :
    Stand aliases (fun k => if k = i then its k ++ [w] else its k) bad here l'.val := by
  obtain ⟨held, mark, address⟩ := h.each i it at_
  rw [put]
  have next := h.set (b := False) (new := { it with checks := v }) at_ (ws := [w]) (by
    show Held aliases _ v.val
    rw [grown]; exact held.snoc made told) (by simpa using mark) address
  exact next.same (fun _ => rfl) (by simp) (fun _ => Iff.rfl)

def blank : request.Item := ⟨alloc.vec.Vec.new _, none, false⟩

theorem Stand.grow {its bad here l} (h : Stand aliases its bad here l) (i : Nat) :
    Stand aliases its bad (fun k => here k ∨ k = i) (l ++ List.replicate (i + 1 - l.length) blank) := by
  refine ⟨fun k x hx => ?_, fun k le => ?_, fun k => ?_⟩
  · rw [List.getElem?_append] at hx
    split at hx
    · exact h.each k x hx
    · rw [List.getElem?_replicate] at hx
      split at hx
      case isFalse => cases hx
      cases hx
      obtain ⟨none, fine⟩ := h.beyond k (by omega)
      rw [none]; exact ⟨Held.nil aliases, by simpa [blank] using fine, rfl⟩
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

variable (aliases)

/-! ## Rules for the collection's own operations -/

theorem ensure_any (items : alloc.vec.Vec request.Item) (i : Std.Usize) : ⦃⌜True⌝⦄ request.ensure_item items i
    ⦃⇓? r => ⌜r.2.val = items.val ++ List.replicate (i.val + 1 - items.val.length) blank⌝⦄ := by
  have walk := loop_partial
    (body := fun (s : alloc.vec.Vec request.Item × Std.Usize) => request.ensure_item_loop.body i s.1 s.2)
    (fun s => s.2.val = s.1.val.length ∧ ∃ n, s.1.val = items.val ++ List.replicate n blank ∧ (n = 0 ∨ s.1.val.length ≤ i.val + 1))
    (fun r => r.val = items.val ++ List.replicate (i.val + 1 - items.val.length) blank)
    (by
      rintro ⟨cur, j⟩ ⟨e, n, same, few⟩
      dsimp only at e same few ⊢
      have len : cur.val.length = items.val.length + n := by rw [same]; simp
      unfold request.ensure_item_loop.body
      asks
      · rename _ = cur.val ++ [_] => grown
        refine ⟨by rw [grown]; simp; omega, n + 1, ?_, .inr ?_⟩
        · rw [grown, same, List.append_assoc, List.replicate_succ']; rfl
        · rw [grown, List.length_append]
          have : j.val ≤ i.val := ‹j ≤ i›
          simp; omega
      · have : ¬ j.val ≤ i.val := ‹¬ j ≤ i›
        rw [same]; congr 2; omega)
    (items, items.len) ⟨rfl, 0, by simp, .inl rfl⟩
  unfold request.ensure_item request.ensure_item_loop
  asks [walk]

theorem path_any (t : descriptor.Target) : ⦃⌜True⌝⦄ descriptor.Target.path t ⦃⇓? r => ⌜r = pathOf t⌝⦄ :=
  partial_iff.mpr fun _ _ e => by cases t <;> cases e <;> rfl

theorem container_any (b : descriptor.Binding) : ⦃⌜True⌝⦄ request.binding_container b ⦃⇓? r => ⌜r.val = itemsOf b⌝⦄ := by
  have one := path_any
  have two := per_item_container_any
  have fallback : ∀ c e, (Str.ofBytes [114, 101, 113, 117, 101, 115, 116, 115] c e).bytes.val = requests := fun _ _ => rfl
  unfold request.binding_container
  asks [one, two]
  all_goals
    rename _ = pathOf b.target => path
    simp only [itemsOf, ← path, Option.bind_none, Option.bind_some, Option.getD_none, fallback]
  · rename Option.map _ none = _ => found
    rw [← found]; rfl
  · rename Option.map _ (some _) = _ => found
    rw [← found]; rfl

theorem active_any (r : descriptor.Requirement) (i : Std.Usize) : ⦃⌜True⌝⦄ request.requirement_active m d r i
    ⦃⇓? b => ⌜b = active m d r.condition i.val⌝⦄ := by
  have one := condition_active_any m d
  unfold request.requirement_active
  asks [one]
  · rw [‹r.condition = none›]; rfl
  · rw [‹r.condition = some _›]; exact id

/-! ## Requirements -/

/-- The wants of one requirement on an item where it is active. -/
noncomputable def onItem (i : Nat) (r : descriptor.Requirement) : List Want :=
  match pathOf r.binding.target with
  | none => [.root r.permission]
  | some path => (names m d r.binding (itemsOf r.binding) i path.val).map (.named r.binding r.permission)

theorem item_checks_any (r : descriptor.Requirement) (regular : Regular r.binding.patterns.val) (items : name.Text)
    (same : items.val = itemsOf r.binding) (i : Std.Usize) (l : alloc.vec.Vec request.Item) :
    ⦃⌜True⌝⦄ request.bind_item_checks m d r items i l aliases
    ⦃⇓? out => ⌜∀ its bad here, Stand aliases its bad here l.val →
      Stand aliases (fun k => if k = i.val then its k ++ onItem m d i.val r else its k) bad here out.val⌝⦄ := by
  obtain ⟨permission, ⟨target, patterns, per, open_⟩, condition⟩ := r
  dsimp only at regular same
  have one := path_any
  have two := item_values_any m d
  have three := fun p s => bind_one_any m ⟨target, patterns, per, open_⟩ regular p s aliases
  have four := fun p => collect_permission_any m ⟨target, patterns, per, open_⟩ regular p aliases
  have walk := fun (ts : alloc.vec.Vec name.Text) => loop_partial
    (body := fun (s : core.slice.iter.Iter name.Text × alloc.vec.Vec request.Item) =>
      request.bind_item_checks_loop.body m permission target patterns per open_ i aliases s.1 s.2)
    (fun s => ∃ before, ts.val = before ++ s.1.remaining ∧ ∀ its bad here, Stand aliases its bad here l.val →
      Stand aliases (fun k => if k = i.val then its k ++ before.map (fun t => .named ⟨target, patterns, per, open_⟩ permission t.val) else its k) bad here s.2.val)
    (fun out => ∀ its bad here, Stand aliases its bad here l.val →
      Stand aliases (fun k => if k = i.val then its k ++ ts.val.map (fun t => .named ⟨target, patterns, per, open_⟩ permission t.val) else its k) bad here out.val)
    (by
      rintro ⟨it, out⟩ ⟨before, split_, inv⟩
      dsimp only at split_ inv ⊢
      unfold request.bind_item_checks_loop.body
      asks [three, index_mut_any]
      all_goals clear one two three four
      · have e := GuardsStand.finished ‹_› ‹_›
        rw [e, List.append_nil] at split_; rw [split_]; exact inv
      · have e := GuardsStand.advanced ‹_› ‹_›
        rename _ ∧ ∀ y, _ = out.val.set _ y => edit
        rename Checks _ _ _ ∧ _ => made
        refine ⟨before ++ [_], by rw [split_, e]; simp; rfl, fun its bad here h => ?_⟩
        refine ((inv its bad here h).gain edit.1 ‹_› made.1 made.2 (edit.2 _)).same (fun k => ?_) (fun _ => Iff.rfl) (fun _ => Iff.rfl)
        by_cases x : k = i.val <;> simp [x])
    (⟨ts.val⟩, l) ⟨[], rfl, fun its bad here h => h.same (by simp) (by simp) (by simp)⟩
  unfold request.bind_item_checks request.bind_item_checks_loop
  simp only [core.slice.iter.iter_eq_ok, alloc.vec.Vec.deref_eq, bind_ok]
  asks [one, two, four, walk, index_mut_any]
  all_goals clear one two three four walk
  · rename _ = pathOf target => path
    rename _ ∧ ∀ y, _ = l.val.set _ y => edit
    rename Checks _ _ _ ∧ _ => made
    have root : target = .Root := by cases target <;> first | rfl | (simp_all [pathOf])
    subst root
    intro its bad here h
    exact h.gain edit.1 ‹_› made.1 made.2 (edit.2 _)
  · rename _ = pathOf target => path
    rename _ = names m d _ _ _ _ => read
    intro told its bad here h
    refine (told its bad here h).same (fun k => ?_) (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    unfold onItem itemsOf
    unfold itemsOf at same
    simp only [← path, Option.bind_some] at same ⊢
    rw [← same, ← read, List.map_map]; rfl

theorem ofItem_eq (i : Nat) (r : descriptor.Requirement) : ofItem m d i r =
    if r.binding.per_item = true ∧ i < count m d (itemsOf r.binding) ∧ active m d r.condition i = true then onItem m d i r else [] := rfl

/-- A requirement is checked on item `k`. -/
def Covers (r : descriptor.Requirement) (k : Nat) : Prop := r.binding.per_item = true ∧ k < count m d (itemsOf r.binding)

theorem requirement_any (r : descriptor.Requirement) (regular : Regular r.binding.patterns.val) (op : alloc.vec.Vec request.Check)
    (l : alloc.vec.Vec request.Item) : ⦃⌜True⌝⦄ request.collect_requirement m d r op l aliases
    ⦃⇓? out => ⌜∀ ws its bad here, Held aliases ws op.val → Stand aliases its bad here l.val →
      Held aliases (ws ++ ofOperation m d r) out.1.val ∧
      Stand aliases (fun k => its k ++ ofItem m d k r) bad (fun k => here k ∨ Covers m d r k) out.2.val⌝⦄ := by
  have one := container_any
  have two := items_to_bind_any m d
  have three := active_any m d
  have four := collect_permission_any m r.binding regular r.permission aliases
  have walk := fun (items : name.Text) (same : items.val = itemsOf r.binding) (n : Std.Usize) (all : n.val = count m d items.val)
      (per : r.binding.per_item = true) => loop_partial
    (body := fun (s : alloc.vec.Vec request.Item × Std.Usize) =>
      request.collect_requirement_loop.body m d r.permission r.binding.target r.binding.patterns r.binding.per_item
        r.binding.wildcard_variables r.condition aliases items n s.1 s.2)
    (fun s => s.2.val ≤ n.val ∧ ∀ its bad here, Stand aliases its bad here l.val →
      Stand aliases (fun k => its k ++ if k < s.2.val then ofItem m d k r else []) bad (fun k => here k ∨ k < s.2.val) s.1.val)
    (fun out => ∀ its bad here, Stand aliases its bad here l.val →
      Stand aliases (fun k => its k ++ ofItem m d k r) bad (fun k => here k ∨ Covers m d r k) out.val)
    (by
      rintro ⟨cur, j⟩ ⟨few, inv⟩
      dsimp only at few inv ⊢
      have five := ensure_any
      have six : ∀ i l, ⦃⌜True⌝⦄ request.bind_item_checks m d ⟨r.permission, ⟨r.binding.target, r.binding.patterns, r.binding.per_item,
          r.binding.wildcard_variables⟩, r.condition⟩ items i l aliases ⦃⇓? out => ⌜∀ its bad here, Stand aliases its bad here l.val →
            Stand aliases (fun k => if k = i.val then its k ++ onItem m d i.val r else its k) bad here out.val⌝⦄ :=
        item_checks_any m d aliases r regular items same
      unfold request.collect_requirement_loop.body
      asks [five, three, six]
      all_goals clear one two three four five six
      · rename _ = cur.val ++ _ => wider
        rename UScalar.val _ = j.val + 1 => next
        rename j < n => lt
        have lt : j.val < n.val := lt
        rename_i told _
        refine ⟨by omega, fun its bad here h => ?_⟩
        have grown := (inv its bad here h).grow j.val
        rw [← wider] at grown
        refine (told _ _ _ grown).same (fun k => ?_) (fun _ => Iff.rfl) (fun k => by rw [next, Nat.lt_succ_iff_lt_or_eq, or_assoc])
        rw [next]
        by_cases x : k = j.val
        · subst x
          rw [if_pos rfl, if_neg (Nat.lt_irrefl _), if_pos (Nat.lt_succ_self _), ofItem_eq,
            if_pos ⟨per, by rw [← same, ← all]; exact lt, by simp_all⟩, List.append_nil]
        · rw [if_neg x]; congr 1
          have e : (k < j.val + 1) = (k < j.val) := propext (by omega)
          simp only [e]
      · rename _ = cur.val ++ _ => wider
        rename UScalar.val _ = j.val + 1 => next
        rename j < n => lt
        have lt : j.val < n.val := lt
        refine ⟨by omega, fun its bad here h => ?_⟩
        have grown := (inv its bad here h).grow j.val
        rw [← wider] at grown
        refine grown.same (fun k => ?_) (fun _ => Iff.rfl) (fun k => by rw [next, Nat.lt_succ_iff_lt_or_eq, or_assoc])
        rw [next]
        by_cases x : k = j.val
        · subst x
          rw [if_neg (Nat.lt_irrefl _), if_pos (Nat.lt_succ_self _), ofItem_eq, if_neg (by rintro ⟨_, _, on⟩; simp_all)]
        · congr 1
          have e : (k < j.val + 1) = (k < j.val) := propext (by omega)
          simp only [e]
      · have ge : ¬ j.val < n.val := ‹¬ j < n›
        have full : j.val = count m d (itemsOf r.binding) := by rw [← same, ← all]; omega
        intro its bad here h
        refine (inv its bad here h).same (fun k => ?_) (fun _ => Iff.rfl) (fun k => by rw [Covers, full]; simp [per])
        rw [full]
        split
        · rfl
        · rw [ofItem_eq, if_neg (by rintro ⟨_, lt, _⟩; contradiction)])
    (l, ⟨0, by decide⟩) ⟨Nat.zero_le _, fun its bad here h => h.same (by simp) (by simp) (by simp)⟩
  unfold request.collect_requirement request.collect_requirement_loop
  asks [one, two, three, four, walk]
  all_goals clear one two three four walk
  all_goals intro ws its bad here held stand
  -- Nothing is added to the items unless the requirement is on them.
  all_goals have idle : (∀ k, ¬ Covers m d r k) → Stand aliases (fun k => its k ++ ofItem m d k r) bad (fun k => here k ∨ Covers m d r k) l.val := fun no =>
    stand.same (fun k => by rw [ofItem_eq, if_neg fun h => no k ⟨h.1, h.2.1⟩, List.append_nil]) (fun _ => Iff.rfl) (fun k => by simp [no k])
  · rename _ = active m d r.condition 0 => on
    rename _ = count m d _ => none
    rename _ = itemsOf r.binding => items
    rename _ = op.val ++ _ => grown
    rename (_ : Std.Usize) = _ => zero
    rw [zero, items] at none
    refine ⟨?_, idle fun k h => by have := h.2; rw [← none] at this; exact Nat.not_lt_zero _ this⟩
    rw [grown, ofOperation, ← on, if_neg (by simp_all), if_neg (by simp_all), if_pos none.symm]
    exact held.snoc ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl
  · rename _ = active m d r.condition 0 => on
    rename _ = count m d _ => none
    rename _ = itemsOf r.binding => items
    rename (_ : Std.Usize) = _ => zero
    rw [zero, items] at none
    refine ⟨?_, idle fun k h => by have := h.2; rw [← none] at this; exact Nat.not_lt_zero _ this⟩
    rw [ofOperation, ← on, if_pos (by simp_all), List.append_nil]
    exact held
  · rename _ = count m d _ => some
    rename _ = itemsOf r.binding => items
    rename ¬ (_ : Std.Usize) = _ => zero
    rename_i told
    refine ⟨?_, told _ _ _ stand⟩
    have more : count m d (itemsOf r.binding) ≠ 0 := by
      rw [← items, ← some]; exact fun e => zero (UScalar.val_inj e)
    have none : ofOperation m d r = [] := by
      unfold ofOperation
      split
      · rfl
      · simp [‹r.binding.per_item = true›]
    rw [none, List.append_nil]; exact held
  · rename _ = active m d r.condition 0 => on
    rename Checks _ _ _ ∧ _ => made
    rename _ = op.val ++ _ => grown
    refine ⟨?_, idle fun k h => ‹¬ _ = true› h.1⟩
    rw [grown, ofOperation, ← on, if_neg (by simp_all), if_pos (by simp_all)]
    refine held.snoc made.1 (made.2.trans ?_)
    rw [direct]; split <;> rfl
  · rename _ = active m d r.condition 0 => on
    refine ⟨?_, idle fun k h => ‹¬ r.binding.per_item = true› h.1⟩
    rw [ofOperation, ← on, if_pos (by simp_all), List.append_nil]
    exact held

/-- Every requirement's checks, in order. -/
theorem requirements_any (regular : ∀ r ∈ d.requirements.val, Regular r.binding.patterns.val) :
    ⦃⌜True⌝⦄ request.bind_message_with_aliases_loop0 d m aliases (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) ⟨0, by decide⟩
    ⦃⇓? out => ⌜∃ op l, out = (d.rpc, d.input, d.disposition, d.effect, d.requirements, d.address, d.batch, d.item_filter,
        d.server_streaming, d.writer, op, l) ∧
      Held aliases (d.requirements.val.flatMap (ofOperation m d)) op.val ∧
      Stand aliases (fun k => d.requirements.val.flatMap (ofItem m d k)) (fun _ => False)
        (fun k => ∃ r ∈ d.requirements.val, Covers m d r k) l.val⌝⦄ := by
  refine loop_partial
    (body := fun (s : alloc.vec.Vec request.Check × alloc.vec.Vec request.Item × Std.Usize) =>
      request.bind_message_with_aliases_loop0.body d m aliases s.1 s.2.1 s.2.2)
    (fun s => Held aliases ((d.requirements.val.take s.2.2.val).flatMap (ofOperation m d)) s.1.val ∧
      Stand aliases (fun k => (d.requirements.val.take s.2.2.val).flatMap (ofItem m d k)) (fun _ => False)
        (fun k => ∃ r ∈ d.requirements.val.take s.2.2.val, Covers m d r k) s.2.1.val) _ ?_ _
    ⟨Held.nil aliases, Stand.start.same (by simp) (by simp) (by simp)⟩
  rintro ⟨op, l, i⟩ ⟨held, stand⟩
  dsimp only at held stand ⊢
  have one := fun r (here : d.requirements.val[i.val]? = some r) =>
    requirement_any m d aliases r (regular r (List.mem_of_getElem? here)) op l
  unfold request.bind_message_with_aliases_loop0.body
  asks [one]
  · rename UScalar.val _ = i.val + 1 => next
    rename d.requirements.val[i.val]? = some _ => here
    rename_i told _
    obtain ⟨a, b⟩ := told _ _ _ _ held stand
    rw [next, take_more here]
    refine ⟨by rw [List.flatMap_append]; simpa using a, b.same (fun k => by simp) (fun _ => Iff.rfl) (fun k => ?_)⟩
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · rintro (⟨r, x, y⟩ | y)
      · exact ⟨r, .inl x, y⟩
      · exact ⟨_, .inr rfl, y⟩
    · rintro ⟨r, x | rfl, y⟩
      · exact .inl ⟨r, x, y⟩
      · exact .inr y
  · have ge : d.requirements.val.length ≤ i.val := Nat.le_of_not_lt ‹¬ i < _›
    simp only [List.take_of_length_le ge] at held stand
    exact ⟨_, _, rfl, held, stand⟩

end AuthzProof.PlanChecks
