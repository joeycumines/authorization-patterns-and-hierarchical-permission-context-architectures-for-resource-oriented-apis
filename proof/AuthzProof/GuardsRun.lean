module
public import AuthzProof.GuardsBack

/-! Walking a mask path back from its end, as the translated code does it (§4.5). -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
open scoped Classical

set_option linter.deprecated.syntax false

namespace AuthzProof.GuardsRun
open Triple GuardRules RequestTree GuardsSplit GuardsStand GuardsWrite GuardsBack
open GuardsTotal (Members)

theorem contains_any (xs : Slice Std.Usize) (x : Std.Usize) :
    ⦃⌜True⌝⦄ guards.contains_index xs x ⦃⇓? r => ⌜r = true ↔ x ∈ xs.val⌝⦄ := by
  have walk := loop_partial
    (body := fun it => guards.contains_index_loop.body x it)
    (fun it => x ∈ xs.val ↔ x ∈ it.remaining) (fun r => r = true ↔ x ∈ xs.val)
    (by
      intro it inv
      unfold guards.contains_index_loop.body
      values <;> grind)
    ⟨xs.val⟩ Iff.rfl
  exact walk

theorem continues_any (m : guards.Member) (after : guards.Position) :
    ⦃⌜True⌝⦄ guards.continues m after ⦃⇓? r => ⌜r = true ↔ On (At after) m⌝⦄ := by
  have one := contains_any
  unfold guards.continues
  values [one]
  · simp [On, *]
  · have child := ‹m.child = some _›
    simp only [On, child, into, if_pos ‹m.collection = true›, At.element, Option.some.injEq, exists_eq_left', reduceCtorEq, false_or]
    exact id
  · have child := ‹m.child = some _›
    simp only [On, child, into, if_neg ‹¬ m.collection = true›, At.message, Option.some.injEq, exists_eq_left', reduceCtorEq, false_or]
    exact id

theorem step_back_any (ms : List Members) (sh : guards.Shape) (e : sh.messages.val = ms) (position after : guards.Position)
    (t : name.Text) (clears : Bool) (w : guards.Written)
    (writes_in : ∀ (i : Std.Usize) (w : guards.Written), ⦃⌜True⌝⦄ guards.Shape.writes_in sh i t after clears w
      ⦃⇓? r => ⌜(r.1 = true ↔ Back ms clears t (At after) (.message i.val)) ∧
        Grew (fun i' j => i' = i.val ∧ ∃ k, Records ms clears t (At after) i.val k j)
          (fun j => ∃ k, Empties ms clears t i.val k j) w r.2⌝⦄) :
    ⦃⌜True⌝⦄ guards.Shape.step_back sh position t after clears w
    ⦃⇓? r => ⌜(∀ q, At r.1 q ↔ At position q ∧ Back ms clears t (At after) q) ∧
      Grew (fun i j => At position (.message i) ∧ ∃ k, Records ms clears t (At after) i k j)
        (fun j => ∃ i, At position (.message i) ∧ ∃ k, Empties ms clears t i k j) w r.2⌝⦄ := by
  have one := contains_any
  have keys := loop_partial
    (body := fun (s : core.slice.iter.Iter Std.Usize × guards.Position) => guards.Shape.step_back_loop0.body after s.1 s.2)
    (fun s => s.2.messages.val = [] ∧ ∃ ys, position.elements.val = ys ++ s.1.remaining ∧
      ∀ y, y ∈ s.2.elements.val ↔ y ∈ ys ∧ y ∈ after.messages.val)
    (fun r => r.1 = after ∧ r.2.messages.val = [] ∧ ∀ y, y ∈ r.2.elements.val ↔ y ∈ position.elements.val ∧ y ∈ after.messages.val)
    (by
      rintro ⟨it, before⟩ ⟨none, ys, split, inv⟩
      dsimp only at none split inv ⊢
      have onward : ∀ x rest (es : List Std.Usize), it.remaining = x :: rest →
          (∀ y, y ∈ es ↔ y ∈ before.elements.val ∨ y = x ∧ x ∈ after.messages.val) →
          ∃ ys, position.elements.val = ys ++ rest ∧ ∀ y, y ∈ es ↔ y ∈ ys ∧ y ∈ after.messages.val := by
        intro x rest es e h
        refine ⟨ys ++ [x], by rw [split, e]; simp, fun y => ?_⟩
        rw [h, inv]; grind
      unfold guards.Shape.step_back_loop0.body
      values [one]
      · have over := finished ‹_› ‹_›
        rw [over, List.append_nil] at split
        exact ⟨trivial, none, split ▸ inv⟩
      · exact ⟨none, onward _ _ _ (advanced ‹_› ‹_›) (by grind)⟩
      · exact ⟨none, onward _ _ _ (advanced ‹_› ‹_›) (by grind)⟩)
    (⟨position.elements.deref.val⟩, ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _, false⟩) ⟨rfl, [], rfl, by simp⟩
  have walk := fun (after' first : guards.Position) (same : after' = after) (h : first.messages.val = []) => loop_partial
    (body := fun (s : core.slice.iter.Iter Std.Usize × guards.Written × guards.Position) =>
      guards.Shape.step_back_loop1.body sh t after' clears s.1 s.2.1 s.2.2)
    (fun s => s.2.2.elements = first.elements ∧ ∃ ys, position.messages.val = ys ++ s.1.remaining ∧
      (∀ y, y ∈ s.2.2.messages.val ↔ y ∈ ys ∧ Back ms clears t (At after) (.message y.val)) ∧
      Grew (fun i j => (∃ y ∈ ys, y.val = i) ∧ ∃ k, Records ms clears t (At after) i k j)
        (fun j => ∃ i, (∃ y ∈ ys, y.val = i) ∧ ∃ k, Empties ms clears t i k j) w s.2.1)
    (fun r => r.1.elements = first.elements ∧
      (∀ y, y ∈ r.1.messages.val ↔ y ∈ position.messages.val ∧ Back ms clears t (At after) (.message y.val)) ∧
      Grew (fun i j => At position (.message i) ∧ ∃ k, Records ms clears t (At after) i k j)
        (fun j => ∃ i, At position (.message i) ∧ ∃ k, Empties ms clears t i k j) w r.2)
    (by
      subst after'
      rintro ⟨it, w', before⟩ ⟨same, ys, split, stay, grew⟩
      dsimp only at same split stay grew ⊢
      have onward : ∀ x rest (es : List Std.Usize) (b : Bool) w'', it.remaining = x :: rest →
          (b = true ↔ Back ms clears t (At after) (.message x.val)) →
          (∀ y, y ∈ es ↔ y ∈ before.messages.val ∨ y = x ∧ b = true) →
          Grew (fun i' j => i' = x.val ∧ ∃ k, Records ms clears t (At after) x.val k j)
            (fun j => ∃ k, Empties ms clears t x.val k j) w' w'' →
          ∃ ys, position.messages.val = ys ++ rest ∧
            (∀ y, y ∈ es ↔ y ∈ ys ∧ Back ms clears t (At after) (.message y.val)) ∧
            Grew (fun i j => (∃ y ∈ ys, y.val = i) ∧ ∃ k, Records ms clears t (At after) i k j)
              (fun j => ∃ i, (∃ y ∈ ys, y.val = i) ∧ ∃ k, Empties ms clears t i k j) w w'' := by
        intro x rest es b w'' e hb h g
        refine ⟨ys ++ [x], by rw [split, e]; simp, fun y => ?_, (grew.trans g).same (fun i j => ?_) fun j => ?_⟩
        · rw [h, stay, hb]; clear g grew; grind
        · simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left]
          refine or_congr_right ⟨?_, ?_⟩ <;> (rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩)
        · simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left]
          refine or_congr_right ⟨fun h => ⟨_, rfl, h⟩, ?_⟩
          rintro ⟨_, rfl, h⟩; exact h
      unfold guards.Shape.step_back_loop1.body
      values [writes_in]
      · have over := finished ‹_› ‹_›
        rw [over, List.append_nil] at split
        subst split
        exact ⟨same, stay, grew⟩
      · exact ⟨same, onward _ _ _ true _ (advanced ‹_› ‹_›) (by simp_all) (by simp_all) (‹_ ∧ Grew ..›).2⟩
      · exact ⟨same, onward _ _ _ false _ (advanced ‹_› ‹_›) (by simp_all) (by simp_all) (‹_ ∧ Grew ..›).2⟩)
    (⟨position.messages.deref.val⟩, w, first) ⟨rfl, [], rfl, by simp [h], .none (by simp) (by simp) _⟩
  unfold guards.Shape.step_back guards.no_position guards.Shape.step_back_loop0 guards.Shape.step_back_loop1
  values [keys, walk]
  · exact (‹_ ∧ _ ∧ _›).1
  · exact (‹_ ∧ _ ∧ _›).2.1
  · obtain ⟨_, _, keep⟩ := ‹_ ∧ _ ∧ _›
    intro same stay grew
    refine ⟨fun q => ?_, grew⟩
    cases q with
    | message i =>
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨a, b⟩ := (stay y).mp hy
        exact ⟨At.message.mpr a, b⟩
      · rintro ⟨⟨y, hy, rfl⟩, b⟩
        exact At.message.mpr ((stay y).mpr ⟨hy, b⟩)
    | element i =>
      simp only [At, same, Back]
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨a, b⟩ := (keep y).mp hy
        exact ⟨⟨y, a, rfl⟩, y, b, rfl⟩
      · rintro ⟨⟨y, hy, rfl⟩, ⟨z, hz, e⟩⟩
        exact ⟨y, (keep y).mpr ⟨hy, UScalar.val_inj e ▸ hz⟩, rfl⟩

/-! ## A whole path, from its end -/

theorem walk_back_any (ms : List Members) (sh : guards.Shape) (e : sh.messages.val = ms) (ts : Slice name.Text)
    (ps : Slice guards.Position) (clears : Bool) (w : guards.Written)
    (long : ps.val.length = ts.val.length + 1) (stood : ∀ k p, ps.val[k]? = some p → Stood ms (ts.val.take k) p)
    (writes_in : ∀ (i : Std.Usize) (t : name.Text) (after : guards.Position) (w : guards.Written),
      ⦃⌜True⌝⦄ guards.Shape.writes_in sh i t after clears w
      ⦃⇓? r => ⌜(r.1 = true ↔ Back ms clears t (At after) (.message i.val)) ∧
        Grew (fun i' j => i' = i.val ∧ ∃ k, Records ms clears t (At after) i.val k j)
          (fun j => ∃ k, Empties ms clears t i.val k j) w r.2⌝⦄) :
    ⦃⌜True⌝⦄ guards.Shape.walk_back sh ts ps clears w
    ⦃⇓? r => ⌜Grew (fun i j => From ts.val 0 (FieldAt ms clears i j)) (fun j => From ts.val 0 (EmptyAt ms clears j)) w r⌝⦄ := by
  have one := fun p after t w => step_back_any ms sh e p after t clears w fun i w => writes_in i t after w
  have two := insert_indices_any
  have walk := fun (first : guards.Position) (right : ∀ q, At first q ↔ Stands ms (ts.val.take ts.val.length) q ∧ Writes ms clears [] q) => loop_partial
    (body := fun (s : guards.Written × Std.Usize × guards.Position) => guards.Shape.walk_back_loop.body sh ts ps clears s.1 s.2.1 s.2.2)
    (fun s => s.2.1.val ≤ ts.val.length ∧
      (∀ q, At s.2.2 q ↔ Stands ms (ts.val.take s.2.1.val) q ∧ Writes ms clears (ts.val.drop s.2.1.val) q) ∧
      Grew (fun i j => From ts.val s.2.1.val (FieldAt ms clears i j)) (fun j => From ts.val s.2.1.val (EmptyAt ms clears j)) w s.1)
    (fun r => Grew (fun i j => From ts.val 0 (FieldAt ms clears i j)) (fun j => From ts.val 0 (EmptyAt ms clears j)) w r)
    (by
      rintro ⟨w', n, after⟩ ⟨le, right, grew⟩
      dsimp only at le right grew ⊢
      have back : ∀ (n' : Std.Usize) p t w'' (next : guards.Position), n'.val + 1 = n.val → ps.val[n'.val]? = some p → ts.val[n'.val]? = some t →
          (∀ q, At next q ↔ At p q ∧ Back ms clears t (At after) q) →
          Grew (fun i j => At p (.message i) ∧ ∃ k, Records ms clears t (At after) i k j)
            (fun j => ∃ i, At p (.message i) ∧ ∃ k, Empties ms clears t i k j) w' w'' →
          n'.val ≤ ts.val.length ∧
          (∀ q, At next q ↔ Stands ms (ts.val.take n'.val) q ∧ Writes ms clears (ts.val.drop n'.val) q) ∧
          Grew (fun i j => From ts.val n'.val (FieldAt ms clears i j)) (fun j => From ts.val n'.val (EmptyAt ms clears j)) w w'' := by
        intro n' p t w'' next e' at_p at_t steps g
        obtain ⟨lt, got⟩ := List.getElem?_eq_some_iff.mp at_t
        rw [← e'] at right grew
        have more : ts.val.take (n'.val + 1) = ts.val.take n'.val ++ [t] := by rw [List.take_add_one, at_t]; rfl
        have rest : ts.val.drop n'.val = t :: ts.val.drop (n'.val + 1) := by rw [← got, List.getElem_cons_drop]
        rw [more] at right
        have here := (stood _ _ at_p).1
        refine ⟨by omega, fun q => ?_, (grew.trans g).same (fun i j => ?_) fun j => ?_⟩
        · rw [steps, here, rest]
          exact and_congr_right fun h => back_iff right h
        · rw [from_back at_t, here]
          exact or_congr_right (and_congr_right fun h => exists_congr fun k => records_same right h)
        · rw [from_back at_t]
          exact or_congr_right (exists_congr fun i => by rw [here])
      unfold guards.Shape.walk_back_loop.body
      values [one]
      · omega
      · omega
      · exact back _ _ _ _ _ ‹_› ‹_› ‹_› (‹_ ∧ Grew ..›).1 (‹_ ∧ Grew ..›).2
      · have none : ¬ 0 < n.val := fun h => ‹¬ n > _› ((Primitives.uscalar_lt_iff ..).mpr h)
        rwa [show n.val = 0 by omega] at grew)
    (w, ts.len, first) ⟨by simp, by simpa using right, .none (fun _ _ => from_end) (fun _ => from_end) _⟩
  unfold guards.Shape.walk_back guards.no_position guards.Shape.walk_back_loop
  values [two, walk]
  · have at_ : (ts.len).val = ts.val.length := by simp
    change (ts.len).val < _
    omega
  · have here := stood _ _ ‹_›
    have all := ‹∀ y : Std.Usize, y ∈ _ ↔ _›
    intro keys q
    rw [and_iff_left writes_nil]
    have at_ : (ts.len).val = ts.val.length := by simp
    rw [show (_ : Std.Usize).val = ts.val.length from at_] at here
    rw [← here.1]
    cases q <;> simp [At, all, keys]

/-! ## Any written path -/

/-- What one path writes: these fields, and these whole messages. -/
def Wrote (ms : List Members) (clears : Bool) (ts : List name.Text) (a b : guards.Written) : Prop :=
  Grew (fun i j => Named ms clears ts i j ∨ Cleared ms clears ts i j) (fun i => Fills ms clears ts i) a b

theorem rest_unique {s : List Std.U8} : ∀ {q c ts us}, Rest q c s ts → Rest q c s us → ts = us := by
  induction s with
  | nil =>
    intro q c ts us h g
    obtain ⟨_, t, a, rfl⟩ := rest_nil.mp h
    obtain ⟨_, u, b, rfl⟩ := rest_nil.mp g
    rw [a.unique b]
  | cons b s ih =>
    intro q c ts us h g
    by_cases tick : b = Tick
    · subst tick; exact ih (rest_tick.mp h) (rest_tick.mp g)
    by_cases read : q = true ∨ b ≠ Dot
    · exact ih ((rest_byte tick read).mp h) ((rest_byte tick read).mp g)
    · obtain ⟨rfl, rfl⟩ : q = false ∧ b = Dot := by simpa using read
      obtain ⟨t, _, a, p, rfl⟩ := rest_dot.mp h
      obtain ⟨u, _, b, p', rfl⟩ := rest_dot.mp g
      rw [a.unique b, ih (rest_path.mpr p) (rest_path.mpr p')]

theorem path_unique {s ts us} (h : Path s ts) (g : Path s us) : ts = us :=
  rest_unique (rest_path.mpr h) (rest_path.mpr g)

theorem write_path_any (ms : List Members) (sh : guards.Shape) (e_ : sh.messages.val = ms) (path : name.Text) (clears : Bool) (w : guards.Written)
    (writes_in : ∀ (i : Std.Usize) (t : name.Text) (after : guards.Position) (w : guards.Written),
      ⦃⌜True⌝⦄ guards.Shape.writes_in sh i t after clears w
      ⦃⇓? r => ⌜(r.1 = true ↔ Back ms clears t (At after) (.message i.val)) ∧
        Grew (fun i' j => i' = i.val ∧ ∃ k, Records ms clears t (At after) i.val k j)
          (fun j => ∃ k, Empties ms clears t i.val k j) w r.2⌝⦄) :
    ⦃⌜True⌝⦄ guards.Shape.write_path sh path clears w
    ⦃⇓? r => ⌜(r.1 = true ∧ ∃ ts, Path path.val ts ∧ Allowed ms ts ∧ Wrote ms clears ts w r.2) ∨
      (r = (false, w) ∧ ¬ Valid ms path)⌝⦄ := by
  have one := split_path_exact
  have two := positions_any sh
  have three := insert_indices_any
  have four := fun ts ps w long stood => walk_back_any ms sh e_ ts ps clears w long stood writes_in
  unfold guards.Shape.write_path
  values [one, two, three, four]
  · rename_i spelt
    exact .inr ⟨trivial, fun ⟨ts, p, _⟩ => by obtain ⟨_, e, _⟩ := (spelt ts).mp p; cases e⟩
  · rename_i spelt _ _ not_allowed
    refine .inr ⟨trivial, fun ⟨ts, p, ok⟩ => ?_⟩
    obtain ⟨_, e, rfl⟩ := (spelt ts).mp p
    cases e
    exact not_allowed (by rw [e_]; exact ok)
  · exact (‹_ ∧ _ ∧ _›).2.1
  · rw [← e_]; exact (‹_ ∧ _ ∧ _›).2.2
  · rename_i segments _ spelt _ positions _ all last at_last whole in_whole again at_again whole' in_whole' w' grew
    obtain ⟨ok, long, stood⟩ := all
    obtain rfl := Option.some.inj (at_last.symm.trans at_again)
    have here := stood _ _ at_last
    rw [show segments.len.val = segments.deref.val.length by simp, List.take_length, e_] at here
    refine .inl ⟨trivial, segments.val, (spelt _).mpr ⟨_, rfl, rfl⟩, e_ ▸ ok, ?_⟩
    refine ⟨fun i j => (grew.fields i j).trans (or_congr_right fields_all), fun i => (grew.whole i).trans ?_⟩
    have a := here.1 (.message i.val)
    have b := here.1 (.element i.val)
    rw [At.message] at a; rw [At.element] at b
    rw [empties_all]
    change i ∈ whole'.val ∨ _ ↔ _
    rw [in_whole' i, in_whole i]
    change ((_ ∨ i ∈ last.messages.val) ∨ i ∈ last.elements.val) ∨ _ ↔ _
    rw [a, b]; simp only [Fills, or_assoc]; exact Iff.rfl

/-- The fields, and the whole messages, that the well-spelt ones of these paths write. -/
def Fielded (ms : List Members) (clears : Bool) (ps : List name.Text) (i j : Nat) : Prop :=
  ∃ p ∈ ps, ∃ ts, Path p.val ts ∧ (Named ms clears ts i j ∨ Cleared ms clears ts i j)
def Filled (ms : List Members) (clears : Bool) (ps : List name.Text) (i : Nat) : Prop :=
  ∃ p ∈ ps, ∃ ts, Path p.val ts ∧ Fills ms clears ts i

/-- What is recorded grew by nothing but `F` and `W`, and by all of them when `full`. -/
def Within (full : Prop) (F : Nat → Nat → Prop) (W : Nat → Prop) (a b : guards.Written) : Prop :=
  ∃ G V, Grew G V a b ∧ (∀ i j, G i j → F i j) ∧ (∀ i, V i → W i) ∧ (full → (∀ i j, F i j → G i j) ∧ ∀ i, W i → V i)

theorem Within.none {F W a} {full : Prop} (no : full → (∀ i j, ¬ F i j) ∧ ∀ i, ¬ W i) : Within full F W a a :=
  ⟨fun _ _ => False, fun _ => False, .none (fun _ _ => id) (fun _ => id) _, fun _ _ => False.elim, fun _ => False.elim,
    fun h => ⟨fun i j => (no h).1 i j, fun i => (no h).2 i⟩⟩
theorem Within.of_grew {F W a b} (h : Grew F W a b) (full) : Within full F W a b :=
  ⟨F, W, h, fun _ _ => id, fun _ => id, fun _ => ⟨fun _ _ => id, fun _ => id⟩⟩
theorem Within.trans {p q r : Prop} {F W G V H U a b c} (h : Within p F W a b) (g : Within q G V b c)
    (f : ∀ i j, F i j ∨ G i j ↔ H i j) (w : ∀ i, W i ∨ V i ↔ U i) (full : r → p ∧ q) : Within r H U a c := by
  obtain ⟨F', W', h, h1, h2, h3⟩ := h
  obtain ⟨G', V', g, g1, g2, g3⟩ := g
  refine ⟨_, _, h.trans g, fun i j x => (f i j).mp (x.imp (h1 i j) (g1 i j)), fun i x => (w i).mp (x.imp (h2 i) (g2 i)), fun x => ?_⟩
  obtain ⟨x, y⟩ := full x
  exact ⟨fun i j z => ((f i j).mpr z).imp ((h3 x).1 i j) ((g3 y).1 i j), fun i z => ((w i).mpr z).imp ((h3 x).2 i) ((g3 y).2 i)⟩
theorem Within.weaken {p q : Prop} {F W G V a b} (h : Within p F W a b) (f : ∀ i j, F i j → G i j) (w : ∀ i, W i → V i)
    (no : ¬ q) : Within q G V a b := by
  obtain ⟨F', W', h, h1, h2, _⟩ := h
  exact ⟨F', W', h, fun i j x => f i j (h1 i j x), fun i x => w i (h2 i x), fun x => (no x).elim⟩

theorem write_paths_any (ms : List Members) (sh : guards.Shape) (e_ : sh.messages.val = ms) (paths : Slice name.Text) (clears : Bool)
    (w : guards.Written)
    (writes_in : ∀ (i : Std.Usize) (t : name.Text) (after : guards.Position) (w : guards.Written),
      ⦃⌜True⌝⦄ guards.Shape.writes_in sh i t after clears w
      ⦃⇓? r => ⌜(r.1 = true ↔ Back ms clears t (At after) (.message i.val)) ∧
        Grew (fun i' j => i' = i.val ∧ ∃ k, Records ms clears t (At after) i.val k j)
          (fun j => ∃ k, Empties ms clears t i.val k j) w r.2⌝⦄) :
    ⦃⌜True⌝⦄ guards.Shape.write_paths sh paths clears w
    ⦃⇓? r => ⌜(r.1 = true ↔ ∀ p ∈ paths.val, Valid ms p) ∧
      Within (r.1 = true) (Fielded ms clears paths.val) (Filled ms clears paths.val) w r.2⌝⦄ := by
  have one := fun p w => write_path_any ms sh e_ p clears w writes_in
  have walk := loop_partial
    (body := fun (s : core.slice.iter.Iter name.Text × guards.Written) => guards.Shape.write_paths_loop.body sh clears s.1 s.2)
    (fun s => ∃ ys, paths.val = ys ++ s.1.remaining ∧ (∀ p ∈ ys, Valid ms p) ∧
      Within True (Fielded ms clears ys) (Filled ms clears ys) w s.2)
    (fun r => (r.1 = true ↔ ∀ p ∈ paths.val, Valid ms p) ∧
      Within (r.1 = true) (Fielded ms clears paths.val) (Filled ms clears paths.val) w r.2)
    (by
      rintro ⟨it, w'⟩ ⟨ys, split, good, sofar⟩
      dsimp only at split good sofar ⊢
      unfold guards.Shape.write_paths_loop.body
      values [one]
      · have over := finished ‹_› ‹_›
        rw [over, List.append_nil] at split
        subst split
        obtain ⟨F', W', h, h1, h2, h3⟩ := sofar
        exact ⟨by simpa using good, F', W', h, h1, h2, fun _ => h3 trivial⟩
      · have next := advanced ‹_› ‹_›
        obtain ⟨_, ts, spelt, ok, wrote⟩ | ⟨e, _⟩ := ‹_ ∨ _›
        · have only : ∀ us, Path _ us ↔ us = ts := fun us => ⟨fun h => path_unique h spelt, fun h => h ▸ spelt⟩
          refine ⟨_, by rw [split, next]; exact List.append_cons .., ?_, sofar.trans (.of_grew wrote True) (fun i j => ?_) (fun i => ?_) fun _ => ⟨trivial, trivial⟩⟩
          · intro p hp
            rcases List.mem_append.mp hp with h | h
            · exact good p h
            · rw [List.mem_singleton.mp h]; exact ⟨ts, spelt, ok⟩
          · simp [Fielded, or_and_right, exists_or, only]
          · simp [Filled, or_and_right, exists_or, only]
        · simp_all
      · have next := advanced ‹_› ‹_›
        obtain ⟨a, _⟩ | ⟨e, bad⟩ := ‹_ ∨ _›
        · simp_all
        · rw [e]
          have inside : ∀ p ∈ ys, p ∈ paths.val := fun p h => by rw [split]; exact List.mem_append_left _ h
          refine ⟨⟨fun h => (by cases h), fun h => (bad (h _ (by rw [split, next]; simp))).elim⟩, ?_⟩
          exact sofar.weaken (fun i j ⟨p, h, x⟩ => ⟨p, inside p h, x⟩) (fun i ⟨p, h, x⟩ => ⟨p, inside p h, x⟩) (by simp))
    (⟨paths.val⟩, w) ⟨[], rfl, by simp, .none fun _ => ⟨by simp [Fielded], by simp [Filled]⟩⟩
  exact walk

end AuthzProof.GuardsRun
