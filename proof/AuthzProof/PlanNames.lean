module
public import AuthzProof.PlanTexts

/-! What an indirect name resolves to is what PlanRules says (§3.4): prefixes turn from the outside in. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
open scoped Classical

set_option linter.deprecated.syntax false

namespace AuthzProof.PlanNames
open Triple RequestTree PlanRules PlanPaths PlanTexts
open GuardsSplit (less_any)

/-! ## Indirect prefixes -/

theorem names_segments_any (n : name.Name) (segments : Slice name.Text) : ⦃⌜True⌝⦄ alias.names_segments n segments
    ⦃⇓? r => ⌜r = true ↔ spelled n = segments.val.map Slice.val⌝⦄ := by
  have walk (same : n.segments.val.length = segments.val.length) := loop_partial
    (body := fun i => alias.names_segments_loop.body segments n.segments i)
    (fun i => ∀ j < i.val, n.segments.val[j]? = segments.val[j]?)
    (fun r => r = true ↔ spelled n = segments.val.map Slice.val)
    (by
      intro i inv
      rw [spelled, texts_inj]
      unfold alias.names_segments_loop.body
      places
      · simp only [Bool.false_eq_true, false_iff]
        intro e
        simp_all
      · intro j lt
        by_cases e : j = i.val
        · subst e; simp_all
        · exact inv j (by omega)
      · simp only [true_iff]
        refine List.ext_getElem? fun j => ?_
        by_cases lt : j < i.val
        · exact inv j lt
        · rw [List.getElem?_eq_none (by grind [Slice.len]), List.getElem?_eq_none (by grind [Slice.len])])
    ⟨0, by decide⟩ (by simp)
  unfold alias.names_segments alias.names_segments_loop
  places
  · simp only [Bool.false_eq_true, false_iff]
    intro e
    have := congrArg List.length e
    simp only [spelled, List.length_map] at this
    exact bne_iff_ne.mp ‹(_ != _) = true› (UScalar.val_inj this)
  · refine walk ?_ trivial
    have same : n.segments.len = segments.len := Decidable.byContradiction fun h => ‹¬ (_ != _) = true› (bne_iff_ne.mpr h)
    exact congrArg UScalar.val same

/-- An alias written as these segments, or as what they stand for. -/
def Written (written canonical : List Bytes) (a : alias.Alias) : Prop := spelled a.supplied = written ∨ spelled a.supplied = canonical

theorem find_any (aliases : Slice alias.Alias) (written canonical : Slice name.Text) : ⦃⌜True⌝⦄ alias.find aliases written canonical
    ⦃⇓? r => ⌜r = aliases.val.find? fun a => decide (Written (written.val.map Slice.val) (canonical.val.map Slice.val) a)⌝⦄ := by
  have one := names_segments_any
  have walk := loop_partial (body := fun it => alias.find_loop.body written canonical it)
    (fun it => (aliases.val.find? fun a => decide (Written (written.val.map Slice.val) (canonical.val.map Slice.val) a)) =
      it.remaining.find? fun a => decide (Written (written.val.map Slice.val) (canonical.val.map Slice.val) a))
    (fun r => r = aliases.val.find? fun a => decide (Written (written.val.map Slice.val) (canonical.val.map Slice.val) a))
    (by
      intro it inv
      rw [inv]
      unfold alias.find_loop.body
      places [one]
      all_goals first
        | (have e := GuardsStand.finished ‹_› ‹_›; rw [e]; rfl)
        | (have e := GuardsStand.advanced ‹_› ‹_›; rw [e, List.find?_cons]; simp_all [Written]; done))
    ⟨aliases.val⟩ rfl
  exact walk

theorem copy_segments_any (segments : Slice name.Text) : ⦃⌜True⌝⦄ alias.copy_segments segments ⦃⇓? out => ⌜out.val = segments.val⌝⦄ := by
  have one := text_clone_any
  have walk := loop_partial
    (body := fun (s : core.slice.iter.Iter name.Text × alloc.vec.Vec name.Text) => alias.copy_segments_loop.body s.1 s.2)
    (fun s => s.2.val ++ s.1.remaining = segments.val) (fun out => out.val = segments.val)
    (by
      rintro ⟨it, copy⟩ inv
      dsimp only at inv ⊢
      rw [← inv]
      unfold alias.copy_segments_loop.body
      places [one]
      all_goals first
        | (have e := GuardsStand.finished ‹_› ‹_›; rw [e]; simp; done)
        | (have e := GuardsStand.advanced ‹_› ‹_›; rw [e]; simp_all; done))
    (⟨segments.val⟩, alloc.vec.Vec.new _) (by simp)
  exact walk

/-- What one more segment does to a name, when nothing in it is missing yet. -/
structure Stepped (found : Option alias.Alias) (before after : alias.Resolution) : Prop where
  same : found = none → after = before
  turned : ∀ a, found = some a → after.indirect = true
  stands : ∀ a n, found = some a → a.resolved = some n → after.segments.val.map Slice.val = spelled n ∧ after.missing = before.missing
  lost : ∀ a, found = some a → a.resolved = none → after.segments = before.segments ∧ after.missing = some ⟨0, by decide⟩

theorem step_any (aliases : Slice alias.Alias) (written : Slice name.Text) (state : alias.Resolution) : ⦃⌜True⌝⦄ alias.step aliases written state
    ⦃⇓? r => ⌜Stepped (aliases.val.find? fun a => decide (Written (written.val.map Slice.val) (state.segments.val.map Slice.val) a)) state r⌝⦄ := by
  generalize e : (aliases.val.find? fun a => decide (Written (written.val.map Slice.val) (state.segments.val.map Slice.val) a)) = found
  have one : ⦃⌜True⌝⦄ alias.find aliases written state.segments.deref ⦃⇓? r => ⌜r = found⌝⦄ :=
    partial_iff.mpr fun _ r h => by rw [← e]; exact of_ok (find_any aliases written _) trivial h
  have two := copy_segments_any
  unfold alias.step
  clear e
  places [one, two]
  all_goals
    subst found
    constructor <;> intros <;> (simp_all [spelled]; done)

/-- A step over the state so far is a turn over what it stands for. -/
theorem turn_step {aliases : List alias.Alias} {written v written' v' : alloc.vec.Vec name.Text} {b b1 : Bool} {t : name.Text}
    {r : alias.Resolution} (hw : written'.val = written.val ++ [t]) (hv : v'.val = v.val ++ [t])
    (st : Stepped (aliases.find? fun a => decide (Written (written'.val.map Slice.val) (v'.val.map Slice.val) a)) ⟨v', b, b1, none⟩ r) :
    turn aliases ⟨written.val.map Slice.val, v.val.map Slice.val, b, none⟩ t.val =
      ⟨written'.val.map Slice.val, r.segments.val.map Slice.val, r.indirect, if r.missing.isSome then some v.val.length else none⟩ ∧
    (r.missing.isSome = true → r.segments = v') := by
  have ew : written.val.map Slice.val ++ [t.val] = written'.val.map Slice.val := by rw [hw]; simp
  have ev : v.val.map Slice.val ++ [t.val] = v'.val.map Slice.val := by rw [hv]; simp
  have f : (aliases.find? fun a => decide (spelled a.supplied = written'.val.map Slice.val ∨ spelled a.supplied = v'.val.map Slice.val)) =
      aliases.find? fun a => decide (Written (written'.val.map Slice.val) (v'.val.map Slice.val) a) :=
    congrArg (aliases.find? ·) (funext fun a => decide_eq_decide.mpr Iff.rfl)
  simp only [turn, Option.isSome_none, Bool.false_eq_true, if_false, ew, ev, f]
  revert st
  generalize (aliases.find? fun a => decide (Written (written'.val.map Slice.val) (v'.val.map Slice.val) a)) = found
  intro st
  cases found with
  | none => have := st.same rfl; subst this; simp
  | some a =>
    have turned := st.turned a rfl
    cases e : a.resolved with
    | none => obtain ⟨s, l⟩ := st.lost a rfl e; simp_all
    | some n => obtain ⟨s, l⟩ := st.stands a n rfl e; simp_all

theorem resolve_any (aliases : Slice alias.Alias) (supplied : Slice name.Text) : ⦃⌜True⌝⦄ alias.resolve aliases supplied
    ⦃⇓? r => ⌜let g := resolved aliases.val (supplied.val.map Slice.val)
      r.segments.val.map Slice.val = g.segments ∧ r.indirect = g.indirect ∧ r.missing.map UScalar.val = g.missing⌝⦄ := by
  have one := text_clone_any
  have two := step_any
  have walk := loop_partial
    (body := fun (s : alloc.vec.Vec name.Text × Bool × Bool × Option Std.Usize × alloc.vec.Vec name.Text × Std.Usize) =>
      alias.resolve_loop.body aliases supplied s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2)
    (fun s => s.2.2.2.2.2.val ≤ supplied.val.length ∧ resolved aliases.val ((supplied.val.take s.2.2.2.2.2.val).map Slice.val) =
      ⟨s.2.2.2.2.1.val.map Slice.val, s.1.val.map Slice.val, s.2.1, s.2.2.2.1.map UScalar.val⟩)
    (fun r => ∃ w, resolved aliases.val (supplied.val.map Slice.val) = ⟨w, r.1.val.map Slice.val, r.2.1, r.2.2.2.map UScalar.val⟩)
    (by
      rintro ⟨v, b, b1, o, written, i⟩ ⟨le, inv⟩
      dsimp only at le inv ⊢
      have next : ∀ t, supplied.val[i.val]? = some t → resolved aliases.val ((supplied.val.take (i.val + 1)).map Slice.val) =
          turn aliases.val ⟨written.val.map Slice.val, v.val.map Slice.val, b, o.map UScalar.val⟩ t.val := by
        intro t h
        rw [List.take_add_one, h, Option.toList_some, List.map_append, resolved, List.foldl_append]
        exact congrArg (turn aliases.val · t.val) inv
      unfold alias.resolve_loop.body
      places [one, two]
      case vc4.isFalse =>
        rw [List.take_of_length_le (by grind [Slice.len])] at inv
        exact ⟨_, inv⟩
      all_goals
        rename supplied.val[i.val]? = some _ => at_
        rename (_ : UScalar .Usize).val = i.val + 1 => e
        have lt := (List.getElem?_eq_some_iff.mp at_).1
        refine ⟨by omega, ?_⟩
        rw [e, next _ at_]
        simp +zetaDelta only [core.option.Option.is_none, core.option.Option.is_some] at *
      · obtain rfl := Option.isNone_iff_eq_none.mp ‹Option.isNone o = true›
        rename _ = written.val ++ [_] => hw
        rename _ = v.val ++ [_] => hv
        rename Stepped _ _ _ => st
        obtain ⟨eq, kept⟩ := turn_step hw hv st
        rw [Option.map_none, eq, if_pos (by assumption), Option.map_some]
        congr 2
        rename (_ : UScalar .Usize).val + 1 = _ => cut
        rw [kept (by assumption)] at cut
        grind [alloc.vec.Vec.len]
      · obtain rfl := Option.isNone_iff_eq_none.mp ‹Option.isNone o = true›
        rename _ = written.val ++ [_] => hw
        rename _ = v.val ++ [_] => hv
        rename Stepped _ _ _ => st
        obtain ⟨eq, kept⟩ := turn_step hw hv st
        rw [Option.map_none, eq, if_neg (by assumption)]
        congr 1
        rename ¬ Option.isSome _ = true => no
        rw [Option.not_isSome_iff_eq_none.mp no]; rfl
      · obtain ⟨x, rfl⟩ := Option.ne_none_iff_exists'.mp (mt Option.isNone_iff_eq_none.mpr ‹¬ Option.isNone o = true›)
        simp_all [turn])
    (alloc.vec.Vec.new _, false, true, none, alloc.vec.Vec.new _, ⟨0, by decide⟩) ⟨by simp, by simp [resolved]⟩
  unfold alias.resolve alias.resolve_loop
  places [walk]
  rename ∃ w, _ => h
  obtain ⟨w, h⟩ := h
  rw [h]
  exact ⟨rfl, rfl, rfl⟩

theorem intercalate_snoc (sep x : Bytes) {xs : List Bytes} (some : xs ≠ []) :
    List.intercalate sep (xs ++ [x]) = List.intercalate sep xs ++ sep ++ x := by
  induction xs with
  | nil => exact absurd rfl some
  | cons a xs ih =>
    cases xs with
    | nil => simp [List.intercalate]
    | cons b xs =>
      have := ih (by simp)
      simp only [List.intercalate, List.cons_append, List.intersperse, List.flatten_cons, List.append_assoc] at this ⊢
      rw [this]

attribute [local spec high] DescriptorSize.extend_any in
theorem join_text_any (a b : name.Text) (s : Str) : ⦃⌜True⌝⦄ name.Text.join a s b ⦃⇓? r => ⌜r.val = a.val ++ s.bytes.val ++ b.val⌝⦄ := by
  have two : ∀ v : alloc.vec.Vec Std.U8, ⦃⌜True⌝⦄ alloc.vec.CloneVec.clone core.clone.CloneU8 v ⦃⇓? r => ⌜r = v⌝⦄ := fun v =>
    partial_iff.mpr fun _ _ e => by rw [alloc.vec.CloneVec.clone_eq_self_iff.mpr (by intros; rfl)] at e; cases e; rfl
  unfold name.Text.join
  places [two]
  all_goals simp_all

theorem join_any (segments : Slice name.Text) : ⦃⌜True⌝⦄ alias.join segments
    ⦃⇓? r => ⌜r.val = List.intercalate [Slash] (segments.val.map Slice.val)⌝⦄ := by
  have one := text_clone_any
  have two := join_text_any
  have walk := fun (first : name.Text) (empty : first.val = []) => loop_partial
    (body := fun (s : name.Text × Std.Usize) => alias.join_loop.body segments s.1 s.2)
    (fun s => s.1.val = List.intercalate [Slash] ((segments.val.take s.2.val).map Slice.val))
    (fun r => r.val = List.intercalate [Slash] (segments.val.map Slice.val))
    (by
      rintro ⟨joined, i⟩ inv
      dsimp only at inv ⊢
      unfold alias.join_loop.body
      places [one, two]
      · obtain rfl := ‹i = _›
        rename segments.val[_]? = some _ => at_
        have lt := (List.getElem?_eq_some_iff.mp at_).1
        rename _ = _ + 1 => e
        rw [e, List.take_add_one, at_]; simp
      · rename segments.val[_]? = some _ => at_
        have lt := (List.getElem?_eq_some_iff.mp at_).1
        rename _ = i.val + 1 => e
        rename _ = joined.val ++ _ ++ _ => long
        have pos : i.val ≠ 0 := fun h => ‹¬ i = _› (UScalar.val_inj h)
        rw [e, List.take_add_one, at_, long, inv, Option.toList_some, List.map_append, List.map_cons, List.map_nil,
          intercalate_snoc]
        · rfl
        · intro h
          have := congrArg List.length h
          simp only [List.length_map, List.length_take, List.length_nil] at this; omega
      · rw [inv, List.take_of_length_le (by grind [Slice.len])])
    (first, ⟨0, by decide⟩) (by simp [empty, List.intercalate])
  unfold alias.join alias.join_loop
  places [walk]
  all_goals rfl

end AuthzProof.PlanNames
