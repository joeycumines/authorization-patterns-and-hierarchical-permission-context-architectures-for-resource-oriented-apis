module
public import AuthzProof.PlanChecks
public import AuthzProof.PlanWrites

/-! The guards each write triggers are checked as PlanRules wants, on the operation or on the write's item (§4.5). -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
open scoped Classical

set_option linter.deprecated.syntax false
set_option linter.deprecated false

namespace AuthzProof.PlanGuards
open Triple RequestTree PlanRules PlanPaths PlanTexts PlanValues PlanItems PlanAddress PlanChecks PlanWrites
open Alternation (Regular)
open Answer (take_more)
open GuardRules (Triggered)

variable (m : request.Message) (d : descriptor.Method) (w : guards.Writer) (aliases : Slice alias.Alias)

/-- The checks wanted join the operation, or item `i` when the write is an item's. -/
def Adds (per : Bool) (i : Nat) (ws : List Want) (op op' : List request.Check) (l l' : List request.Item) : Prop :=
  ∀ ows its bad here, Held aliases ows op → Stand aliases its bad here l →
    Held aliases (ows ++ if per then [] else ws) op' ∧
    Stand aliases (fun k => its k ++ if per = true ∧ k = i then ws else []) bad (fun k => here k ∨ per = true ∧ k = i ∧ ws ≠ []) l'

variable {aliases}

theorem Adds.none {per i op l} : Adds aliases per i [] op op l l := fun ows its bad here h s =>
  ⟨by simpa using h, s.same (by simp) (fun _ => Iff.rfl) (by simp)⟩

theorem Adds.trans {per i xs ys op op' op'' l l' l''} (a : Adds aliases per i xs op op' l l') (b : Adds aliases per i ys op' op'' l' l'') :
    Adds aliases per i (xs ++ ys) op op'' l l'' := fun ows its bad here h s => by
  obtain ⟨h, s⟩ := a _ _ _ _ h s
  obtain ⟨h, s⟩ := b _ _ _ _ h s
  refine ⟨?_, s.same (fun k => ?_) (fun _ => Iff.rfl) (fun k => ?_)⟩
  · cases per <;> simpa using h
  · by_cases e : per = true ∧ k = i <;> simp [e]
  · by_cases x : xs = [] <;> by_cases y : ys = [] <;> simp [x, y]

variable (aliases)

theorem push_check_any (i : Std.Usize) (c : request.Check) (want : Want) (made : Checks aliases.val want c ∧ c.reported = want.permission.key)
    (op : alloc.vec.Vec request.Check) (l : alloc.vec.Vec request.Item) : ⦃⌜True⌝⦄ request.push_writer_check w i c op l
    ⦃⇓? r => ⌜Adds aliases w.binding.per_item i.val [want] op.val r.1.val l.val r.2.val⌝⦄ := by
  have one := ensure_any
  unfold request.push_writer_check
  asks [one, index_mut_any]
  · rename _ = l.val ++ _ => wider
    rename _ ∧ ∀ y, _ = _ => edit
    rename w.binding.per_item = true => per
    intro ows its bad here h s
    rw [per]
    refine ⟨by simpa using h, ?_⟩
    have grown := s.grow i.val
    rw [← wider] at grown
    exact (grown.gain edit.1 ‹_› made.1 made.2 (edit.2 _)).same (fun k => by by_cases e : k = i.val <;> simp [e]) (fun _ => Iff.rfl) (by simp)
  · rename _ = op.val ++ _ => grown
    rename ¬ w.binding.per_item = true => per
    intro ows its bad here h s
    simp only [per]
    refine ⟨?_, s.same (by simp) (fun _ => Iff.rfl) (by simp)⟩
    rw [grown]; simpa using h.snoc made.1 made.2

/-- What one guard checks for one name. -/
noncomputable def guardWants (upsert : Bool) (s : Bytes) (g : descriptor.Permission) : List Want :=
  .named w.binding g s ::
    match w.binding.target with
    | .Resource p => if upsert = true ∧ w.operation ≠ .Create then [.named { w.binding with target := .ParentOf p } g s] else []
    | _ => []

theorem guards_any (regular : Regular w.binding.patterns.val) (i : Std.Usize) (upsert : Bool) (gs : Slice descriptor.Permission)
    (s : name.Text) (op : alloc.vec.Vec request.Check) (l : alloc.vec.Vec request.Item) :
    ⦃⌜True⌝⦄ request.apply_writer_guards m w i upsert gs s op l aliases
    ⦃⇓? r => ⌜Adds aliases w.binding.per_item i.val (gs.val.flatMap (guardWants w upsert s.val)) op.val r.1.val l.val r.2.val⌝⦄ := by
  have one := fun g => bind_one_any m w.binding regular g s aliases
  have up := fun p g => bind_one_any m { w.binding with target := .ParentOf p } regular g s aliases
  have walk := loop_partial
    (body := fun (t : guards.Writer × alloc.vec.Vec request.Check × alloc.vec.Vec request.Item × Std.Usize) =>
      request.apply_writer_guards_loop.body m i upsert gs s aliases t.1 t.2.1 t.2.2.1 t.2.2.2)
    (fun t => t.1 = w ∧ Adds aliases w.binding.per_item i.val ((gs.val.take t.2.2.2.val).flatMap (guardWants w upsert s.val)) op.val t.2.1.val l.val t.2.2.1.val)
    (fun r => Adds aliases w.binding.per_item i.val (gs.val.flatMap (guardWants w upsert s.val)) op.val r.1.val l.val r.2.val)
    (by
      rintro ⟨w', op', l', j⟩ ⟨rfl, inv⟩
      dsimp only at inv ⊢
      have push := push_check_any w' aliases
      -- One guard adds its own check, and then its parent's where an upsert may create the resource.
      have next : ∀ g (op1 op2 : alloc.vec.Vec request.Check) (l1 l2 : alloc.vec.Vec request.Item) extra (n : Std.Usize),
          gs.val[j.val]? = some g → n.val = j.val + 1 → Adds aliases w'.binding.per_item i.val [.named w'.binding g s.val] op'.val op1.val l'.val l1.val →
          Adds aliases w'.binding.per_item i.val extra op1.val op2.val l1.val l2.val → guardWants w' upsert s.val g = .named w'.binding g s.val :: extra →
          Adds aliases w'.binding.per_item i.val ((gs.val.take n.val).flatMap (guardWants w' upsert s.val)) op.val op2.val l.val l2.val := by
        intro g op1 op2 l1 l2 extra n at_ e a b wants
        have := inv.trans (a.trans b)
        rw [e, take_more at_, List.flatMap_append]
        simpa [wants] using this
      have same : ∀ o, w'.operation = o → { w' with operation := o } = w' := by rintro _ rfl; rfl
      have still : ∀ o t, w'.operation = o → w'.binding.target = t →
          { w' with operation := o, binding := { w'.binding with target := t } } = w' := by rintro _ _ rfl rfl; rfl
      have again := fun o => push_check_any { w' with operation := o } aliases
      unfold request.apply_writer_guards_loop.body
      asks [one, up, push, again]
      all_goals clear one up push again
      all_goals try
        (refine ⟨?_, ?_⟩
         · first
           | rfl
           | trivial
           | exact same _ ‹_›
           | exact still _ _ ‹_› ‹_›
         · first
           | (refine next _ _ _ _ _ [] _ ‹_› ‹_› ‹_› Adds.none ?_; unfold guardWants; split <;> simp_all; done)
           | (refine next _ _ _ _ _ _ _ ‹_› ‹_› (by assumption) (by assumption) ?_; simp_all [guardWants]; done))
      rwa [List.take_of_length_le (Nat.le_of_not_lt (show ¬ j.val < gs.val.length from ‹¬ j < _›))] at inv)
    (w, op, l, ⟨0, by decide⟩) ⟨rfl, by simpa using Adds.none⟩
  exact walk

theorem guard_names_any (regular : Regular w.binding.patterns.val) (i : Std.Usize) (upsert : Bool) (gs : Slice descriptor.Permission)
    (ns : Slice name.Text) (op : alloc.vec.Vec request.Check) (l : alloc.vec.Vec request.Item) :
    ⦃⌜True⌝⦄ request.apply_writer_names m w i upsert gs ns op l aliases
    ⦃⇓? r => ⌜Adds aliases w.binding.per_item i.val ((ns.val.map Slice.val).flatMap fun s => gs.val.flatMap (guardWants w upsert s))
      op.val r.1.val l.val r.2.val⌝⦄ := by
  have one := guards_any m w aliases regular i upsert gs
  have walk := loop_partial
    (body := fun (t : core.slice.iter.Iter name.Text × alloc.vec.Vec request.Check × alloc.vec.Vec request.Item) =>
      request.apply_writer_names_loop.body m w i upsert gs aliases t.1 t.2.1 t.2.2)
    (fun t => ∃ before, ns.val = before ++ t.1.remaining ∧ Adds aliases w.binding.per_item i.val
      ((before.map Slice.val).flatMap fun s => gs.val.flatMap (guardWants w upsert s)) op.val t.2.1.val l.val t.2.2.val)
    (fun r => Adds aliases w.binding.per_item i.val ((ns.val.map Slice.val).flatMap fun s => gs.val.flatMap (guardWants w upsert s))
      op.val r.1.val l.val r.2.val)
    (by
      rintro ⟨it, op', l'⟩ ⟨before, split_, inv⟩
      dsimp only at split_ inv ⊢
      unfold request.apply_writer_names_loop.body
      asks [one]
      all_goals clear one
      · have e := GuardsStand.finished ‹_› ‹_›
        rw [e, List.append_nil] at split_; rw [split_]; exact inv
      · have e := GuardsStand.advanced ‹_› ‹_›
        refine ⟨before ++ [_], by rw [split_, e, List.append_assoc]; rfl, ?_⟩
        rw [List.map_append, List.flatMap_append]
        exact inv.trans (by simpa using ‹Adds _ _ _ _ op'.val _ _ _›))
    (⟨ns.val⟩, op, l) ⟨[], rfl, by simpa using Adds.none⟩
  unfold request.apply_writer_names request.apply_writer_names_loop
  asks
  exact walk trivial

/-- **One write.** What it selects triggers guards, and those join the checks. -/
theorem write_any (i : Std.Usize) (here : d.writer = some w) (regular : Regular w.binding.patterns.val) (op : alloc.vec.Vec request.Check)
    (l : alloc.vec.Vec request.Item) : ⦃⌜True⌝⦄ request.apply_writer_step m d i op l aliases
    ⦃⇓? r => ⌜∃ s t, Selects m d w i.val s ∧ Triggered w s t ∧ r.1 = t.invalid ∧
      Adds aliases w.binding.per_item i.val (ofGuards m d w i.val t.guards.val) op.val r.2.1.val l.val r.2.2.val⌝⦄ := by
  have one := writer_selection_any m d w i
  have two := GuardsExact.select_any w (GuardsSelect.writes_in_any w.shape)
  have three := writer_names_any m d w i
  have four := fun up gs ns => guard_names_any m w aliases regular i up gs ns op l
  unfold request.apply_writer_step
  simp only [here]
  mvcgen [-GuardsTotal.select_spec, one, two, three, four]
  all_goals clear one two three four
  rename Selects _ _ _ _ _ => picked
  rename PlanWrites.texts _ = _ => names
  rename Adds _ _ _ _ _ _ _ _ => added
  refine ⟨_, _, picked, by assumption, rfl, ?_⟩
  rw [picked.2.2] at added
  unfold ofGuards
  rw [← names]
  exact added

/-! ## Every write -/

/-- The writes before `n`, applied. -/
def Applied (t : Nat → guards.Writes) (n : Nat) (op op' : List request.Check) (l l' : List request.Item) (invalid : Bool) : Prop :=
  (∀ i < n, ∃ s, Selects m d w i s ∧ Triggered w s (t i)) ∧
  (invalid = true ↔ w.binding.per_item = false ∧ 0 < n ∧ (t 0).invalid = true) ∧
  ∀ ows its bad here, Held aliases ows op → Stand aliases its bad here l →
    Held aliases (ows ++ if w.binding.per_item = false ∧ 0 < n then ofGuards m d w 0 (t 0).guards.val else []) op' ∧
    Stand aliases (fun k => its k ++ if w.binding.per_item = true ∧ k < n then ofGuards m d w k (t k).guards.val else [])
      (fun k => bad k ∨ w.binding.per_item = true ∧ k < n ∧ (t k).invalid = true)
      (fun k => here k ∨ w.binding.per_item = true ∧ k < n ∧ (ofGuards m d w k (t k).guards.val ≠ [] ∨ (t k).invalid = true)) l'

variable {m d w aliases} in
/-- One more write is applied. Where it is malformed, the operation or its item is marked. -/
theorem Applied.step {t : Nat → guards.Writes} {i : Nat} {op op' op'' l l' l'' l3 bad bad'} {s : guards.Selection} {t' : guards.Writes}
    (h : Applied m d w aliases t i op op' l l' bad) (lt : i < writes m d w) (picked : Selects m d w i s) (triggered : Triggered w s t')
    (added : Adds aliases w.binding.per_item i (ofGuards m d w i t'.guards.val) op' op'' l' l'')
    (marked : ∀ its bad here, Stand aliases its bad here l'' → Stand aliases its (fun k => bad k ∨ w.binding.per_item = true ∧ k = i ∧ t'.invalid = true)
      (fun k => here k ∨ w.binding.per_item = true ∧ k = i ∧ t'.invalid = true) l3)
    (said : bad' = true ↔ bad = true ∨ w.binding.per_item = false ∧ t'.invalid = true) :
    ∃ t, Applied m d w aliases t (i + 1) op op'' l l3 bad' := by
  obtain ⟨each, all, sums⟩ := h
  have alone : w.binding.per_item = false → i = 0 := fun per => by rw [writes, if_neg (by simp [per])] at lt; omega
  refine ⟨fun k => if k = i then t' else t k, fun k hk => ?_, ?_, fun ows its was here held stand => ?_⟩
  · by_cases e : k = i
    · subst e; simpa using ⟨s, picked, triggered⟩
    · simpa [e] using each k (by omega)
  · rw [said, all]
    cases per : w.binding.per_item
    · have := alone per; subst this; simp
    · simp
  · obtain ⟨held, stand⟩ := sums _ _ _ _ held stand
    obtain ⟨held, stand⟩ := added _ _ _ _ held stand
    constructor
    · cases per : w.binding.per_item
      · have := alone per; subst this; simpa [per] using held
      · simpa [per] using held
    · refine (marked _ _ _ stand).same (fun k => ?_) (fun k => ?_) (fun k => ?_)
      all_goals
        cases per : w.binding.per_item
        · simp
        · by_cases e : k = i
          · subst e; simp [or_assoc]
          · have a : (k < i + 1) = (k < i) := propext (by omega)
            simp [e, a]

theorem writes_any (here : d.writer = some w) (regular : Regular w.binding.patterns.val) (op : alloc.vec.Vec request.Check)
    (l : alloc.vec.Vec request.Item) : ⦃⌜True⌝⦄ request.apply_writer m d op l aliases
    ⦃⇓? r => ⌜∃ t, Applied m d w aliases t (writes m d w) op.val r.2.1.val l.val r.2.2.val r.1⌝⦄ := by
  have one := writer_count_any m d w
  have two := fun i op l => write_any m d w aliases i here regular op l
  have walk := fun (n : Std.Usize) (all : n.val = writes m d w) => loop_partial
    (body := fun (s : alloc.vec.Vec request.Check × alloc.vec.Vec request.Item × Bool × Std.Usize) =>
      request.apply_writer_loop.body m d.rpc d.input d.disposition d.effect d.requirements d.address d.batch d.item_filter
        d.server_streaming (some w) aliases n w.binding.per_item s.1 s.2.1 s.2.2.1 s.2.2.2)
    (fun s => s.2.2.2.val ≤ n.val ∧ ∃ t, Applied m d w aliases t s.2.2.2.val op.val s.1.val l.val s.2.1.val s.2.2.1)
    (fun r => ∃ t, Applied m d w aliases t (writes m d w) op.val r.2.1.val l.val r.2.2.val r.1)
    (by
      rintro ⟨op', l', bad, i⟩ ⟨few, t, inv⟩
      dsimp only at few inv ⊢
      have whole : (⟨d.rpc, d.input, d.disposition, d.effect, d.requirements, d.address, d.batch, d.item_filter,
          d.server_streaming, some w⟩ : descriptor.Method) = d := by rw [← here]
      have three := ensure_any
      unfold request.apply_writer_loop.body
      simp only [whole]
      asks [two, three, index_mut_any]
      all_goals clear one two three
      all_goals try
        rename ∃ s t, _ => write
        rename UScalar.val _ = i.val + 1 => next
        have lt : i.val < n.val := ‹i < n›
        obtain ⟨s, t', picked, triggered, says, added⟩ := write
        rw [next]
        refine ⟨lt, inv.step (all ▸ lt) picked triggered added ?_ ?_⟩
      · rename _ = _ ++ List.replicate _ _ => wider
        rename _ ∧ ∀ y, _ = _ => edit
        have yes : t'.invalid = true := says ▸ ‹_›
        intro its was here stand
        have grown := stand.grow i.val
        rw [← wider] at grown
        obtain ⟨held, _, address⟩ := grown.each _ _ edit.1
        rename request.Item × _ => pick
        rw [edit.2]
        exact (grown.set (new := { pick.1 with invalid := true }) (ws := []) (b := True) edit.1 (by simpa using held) (by simp) address).same (by simp)
          (fun k => by simp [yes, ‹w.binding.per_item = true›]) (fun k => by simp [yes, ‹w.binding.per_item = true›])
      · simp [‹w.binding.per_item = true›]
      · intro its was here stand
        exact stand.same (fun _ => rfl) (by simp [‹¬ w.binding.per_item = true›]) (by simp [‹¬ w.binding.per_item = true›])
      · have yes : t'.invalid = true := says ▸ ‹_›
        simp [yes, ‹¬ w.binding.per_item = true›]
      · have no : ¬ t'.invalid = true := says ▸ ‹_›
        intro its was here stand
        exact stand.same (fun _ => rfl) (by simp [no]) (by simp [no])
      · have no : ¬ t'.invalid = true := says ▸ ‹_›
        simp [no]
      · have full : i.val = writes m d w := by have : ¬ i.val < n.val := ‹¬ i < n›; omega
        exact ⟨t, full ▸ inv⟩)
    (op, l, false, ⟨0, by decide⟩) ⟨Nat.zero_le _, fun _ => ⟨alloc.vec.Vec.new _, false⟩, by
      refine ⟨fun _ h => absurd h (Nat.not_lt_zero _), by simp, fun ows its bad here h s => ⟨by simpa using h, s.same (by simp) (by simp) (by simp)⟩⟩⟩
  unfold request.apply_writer request.apply_writer_loop
  simp only [here]
  asks [one, walk]
  exact id

end AuthzProof.PlanGuards
