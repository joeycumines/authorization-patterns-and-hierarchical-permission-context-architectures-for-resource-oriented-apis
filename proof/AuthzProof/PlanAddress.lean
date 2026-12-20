module
public import AuthzProof.PlanNames
public import AuthzProof.PlanPlaces
public import AuthzProof.PlanItems
public import AuthzProof.AnswerDisclosure

/-! The address a supplied name stands for, and the check made there, are those PlanRules gives (§§3.4, 4.1). -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
open scoped Classical

set_option linter.deprecated.syntax false
set_option linter.deprecated false

namespace AuthzProof.PlanAddress
open Triple RequestTree PlanRules PlanPaths PlanTexts PlanNames PlanPlaces
open Scan (First)
open Hierarchy (Binds Overlaps above)
open Alternation (Regular Alternates)

/-! ## Lists that match position by position -/

theorem Each.nil {R : α → β → Prop} : Each R [] [] := ⟨rfl, by simp⟩

theorem Each.snoc {R : α → β → Prop} {xs ys x y} (h : Each R xs ys) (r : R x y) : Each R (xs ++ [x]) (ys ++ [y]) := by
  refine ⟨by simp [h.1], fun i a b ha hb => ?_⟩
  rw [List.getElem?_append] at ha hb
  have len := h.1
  by_cases lt : i < xs.length
  · rw [if_pos lt] at ha; rw [if_pos (by omega)] at hb; exact h.2 i a b ha hb
  · rw [if_neg lt] at ha; rw [if_neg (by omega)] at hb
    rw [List.getElem?_singleton] at ha hb
    split at ha <;> split at hb <;> simp_all

/-! ## A direct name -/

theorem locate_any (b : descriptor.Binding) (s : name.Text) : ⦃⌜True⌝⦄ request.locate b s ⦃⇓? a => ⌜Located b s.val a⌝⦄ := by
  have one := root_parent_any
  have two := name_parse_any
  have three := concrete_any
  have four := parts_any
  have five := restrict_any
  have walk := fun (ps : alloc.vec.Vec name.Text) => loop_partial
    (body := fun it => request.locate_loop.body b.wildcard_variables ps it)
    (fun it => ∃ before, b.patterns.val = before ++ it.remaining ∧ ∀ p ∈ before, ¬ ∃ q, Narrows b.wildcard_variables.val p (texts ps) q)
    (fun a => if ∃ p ∈ b.patterns.val, ∃ q, Narrows b.wildcard_variables.val p (texts ps) q then
      ∃ p q, First (fun p => ∃ q, Narrows b.wildcard_variables.val p (texts ps) q) b.patterns.val p ∧
        Narrows b.wildcard_variables.val p (texts ps) q ∧ a = .Wildcard q
      else a = .Unbound)
    (by
      rintro it ⟨before, split_, no⟩
      unfold request.locate_loop.body
      places [five]
      · have e := GuardsStand.finished ‹_› ‹_›
        rw [e, List.append_nil] at split_
        have none : ¬ ∃ p ∈ b.patterns.val, ∃ q, Narrows b.wildcard_variables.val p (texts ps) q := by
          rw [split_]; rintro ⟨p, hp, h⟩; exact no p hp h
        simp only [none, if_false]
      · have e := GuardsStand.advanced ‹_› ‹_›
        rename domain.Pattern => p
        refine ⟨before ++ [p], by rw [split_, e]; simp, fun x hx => ?_⟩
        rcases List.mem_append.mp hx with hx | hx
        · exact no x hx
        · obtain rfl := List.mem_singleton.mp hx
          rintro ⟨q, h⟩
          rename ∀ q, ¬ Narrows _ _ _ q => refuse
          exact refuse q h
      · have e := GuardsStand.advanced ‹_› ‹_›
        rename Narrows _ _ _ _ => h
        rename_i p _ q _ _
        have first : First (fun p => ∃ q, Narrows b.wildcard_variables.val p (texts ps) q) b.patterns.val _ :=
          ⟨⟨_, h⟩, before, _, by rw [split_, e], no⟩
        rw [if_pos ⟨_, first.mem, _, h⟩]
        exact ⟨_, _, first, h, rfl⟩)
    ⟨b.patterns.val⟩ ⟨[], by simp, by simp⟩
  unfold request.locate request.locate_loop
  have long : ∀ c, Slice.len s > (⟨65536, c⟩ : Std.Usize) ↔ 65536 < s.val.length := fun _ => Iff.rfl
  places [one, two, three, four]
  all_goals try intro told
  all_goals clear one two three four five
  all_goals simp +zetaDelta only [long, decide_eq_true_eq] at *
  all_goals unfold Located
  · rw [if_pos (by assumption)]
  all_goals try rw [if_neg ‹¬ 65536 < s.val.length›]
  · rw [if_pos (by assumption), if_neg (by simp_all)]
  · rw [if_pos (by assumption), if_neg (by simp_all)]
  · rw [if_pos (by assumption)]
    simp only [‹b.target = _›, descriptor.Target.Parent.injEq, exists_eq', true_and]
    exact told
  · rw [if_pos (by assumption), if_neg (by simp_all)]
  · rename ∀ p, _ ↔ Spells s.val p => spells
    have here := (spells _).mp rfl
    rw [if_neg (by assumption), if_pos ⟨_, here⟩]
    exact ⟨_, here, told⟩
  · rename ∀ p, _ ↔ Spells s.val p => spells
    rename texts _ = _ => pieces
    have no : ¬ ∃ n, Spells s.val n := fun ⟨n, h⟩ => nomatch (spells n).mpr h
    simp only [if_neg ‹¬ 65536 < s.val.length›, if_neg ‹¬ s.val = []›, if_neg no, ← pieces]
    exact walk _ trivial

/-! ## A name with an unresolved segment -/

theorem widen_any (p : domain.Pattern) (segments : Slice name.Text) (k : Std.Usize) : ⦃⌜True⌝⦄ request.widen p segments k
    ⦃⇓? r => ⌜match r with
      | some q => ∃ v, p.atoms.val[k.val]? = some (.Id v) ∧ Narrows [v] p (segments.val.map Slice.val) q
      | none => ∀ v q, p.atoms.val[k.val]? = some (.Id v) → ¬ Narrows [v] p (segments.val.map Slice.val) q⌝⦄ := by
  have one := restrict_any
  have two := text_clone_any
  unfold request.widen
  places [one, two]
  · intro v q h
    have := (List.getElem?_eq_some_iff.mp h).1
    rename k ≥ _ => over
    exact absurd (show p.atoms.val.length ≤ k.val from over) (by omega)
  · intro v q h; simp_all
  · intro told
    rename p.atoms.val[k.val]? = some _ => at_
    rename _ = (alloc.vec.Vec.new name.Text).val ++ [_] => alone
    rw [show (alloc.vec.Vec.deref _).val = _ from alone, alloc.vec.Vec.new_val, List.nil_append] at told
    split at told
    · exact ⟨_, at_, told⟩
    · intro v q h
      rw [at_] at h; cases h; exact told q

/-- Widening, once the unresolved segment is open and every other one is in order. -/
def Widens (ws : List Bytes) (k : Nat) (p q : domain.Pattern) : Prop := ∃ v, p.atoms.val[k]? = some (.Id v) ∧ Narrows [v] p ws q

theorem candidates_any (b : descriptor.Binding) (segments : Slice name.Text) (k : Std.Usize) :
    ⦃⌜True⌝⦄ request.candidates b segments k ⦃⇓? a => ⌜Possible b (segments.val.map Slice.val) k.val a⌝⦄ := by
  have one := widen_any
  have two := segment_any
  have three := text_clone_any
  have ranges := fun (ws : alloc.vec.Vec name.Text) => loop_partial
    (body := fun (s : core.slice.iter.Iter domain.Pattern × alloc.vec.Vec domain.Pattern) =>
      request.candidates_loop0_loop0.body k ws s.1 s.2)
    (fun s => ∃ before, b.patterns.val = before ++ s.1.remaining ∧
      Each (Widens (texts ws) k.val) (before.filter fun p => decide (∃ q, Widens (texts ws) k.val p q)) s.2.val)
    (fun out => Each (Widens (texts ws) k.val) (b.patterns.val.filter fun p => decide (∃ q, Widens (texts ws) k.val p q)) out.val)
    (by
      rintro ⟨it, out⟩ ⟨before, split_, inv⟩
      dsimp only at split_ inv ⊢
      unfold request.candidates_loop0_loop0.body
      places [one]
      all_goals try clear one two three
      · have e := GuardsStand.finished ‹_› ‹_›
        rw [e, List.append_nil] at split_; rw [split_]; exact inv
      · have e := GuardsStand.advanced ‹_› ‹_›
        rename ∀ v q, _ → ¬ _ => refuse
        refine ⟨before ++ [_], by rw [split_, e]; simp; rfl, ?_⟩
        rw [List.filter_append, List.filter_cons, if_neg, List.filter_nil, List.append_nil]; exact inv
        rw [decide_eq_true_eq]
        rintro ⟨q, v, at_, h⟩; exact refuse v q at_ h
      · have e := GuardsStand.advanced ‹_› ‹_›
        rename ∃ v, _ => wide
        rename _ = out.val ++ [_] => grown
        refine ⟨before ++ [_], by rw [split_, e]; simp; rfl, ?_⟩
        rw [List.filter_append, List.filter_cons, if_pos (decide_eq_true ⟨_, wide⟩), List.filter_nil, grown]
        exact Each.snoc inv wide)
    (⟨b.patterns.val⟩, alloc.vec.Vec.new _) ⟨[], rfl, Each.nil⟩
  have every := fun (out : alloc.vec.Vec domain.Pattern) (none : out.val = []) => loop_partial
    (body := fun (s : core.slice.iter.Iter domain.Pattern × alloc.vec.Vec domain.Pattern) => request.candidates_loop0_loop1.body s.1 s.2)
    (fun s => s.2.val ++ s.1.remaining = b.patterns.val) (fun out => out.val = b.patterns.val)
    (by
      rintro ⟨it, out⟩ inv
      dsimp only at inv ⊢
      rw [← inv]
      unfold request.candidates_loop0_loop1.body
      places
      all_goals first
        | (have e := GuardsStand.finished ‹_› ‹_›; rw [e]; simp; done)
        | (have e := GuardsStand.advanced ‹_› ‹_›; rw [e]; simp_all; done))
    (⟨b.patterns.val⟩, out) (by simp [none])
  -- The segments read so far, with the unresolved one open.
  have walk := loop_partial
    (body := fun (s : alloc.vec.Vec name.Text × Std.Usize) => request.candidates_loop0.body b segments k s.1 s.2)
    (fun s => s.2.val ≤ segments.val.length ∧ texts s.1 = ((segments.val.map Slice.val).set k.val [Dash]).take s.2.val ∧
      ∀ (i : Nat) t, i < s.2.val → segments.val[i]? = some t → i ≠ k.val → Segment t.val)
    (fun a => Possible b (segments.val.map Slice.val) k.val a)
    (by
      rintro ⟨ws, i⟩ ⟨le, inv, fine⟩
      dsimp only at le inv fine ⊢
      have dash : ∀ c d, (Str.ofBytes [45] c d).bytes.val = [Dash] := fun _ _ => rfl
      have len : ((segments.val.map Slice.val).set k.val [Dash]).length = segments.val.length := by simp
      have read : ∀ t, segments.val[i.val]? = some t →
          ((segments.val.map Slice.val).set k.val [Dash])[i.val]? = some (if i.val = k.val then [Dash] else t.val) := by
        intro t h
        have := (List.getElem?_eq_some_iff.mp h).1
        rw [List.getElem?_set]
        by_cases e : k.val = i.val
        · rw [if_pos e, if_pos (by simpa [e] using this), if_pos e.symm]
        · rw [if_neg e, if_neg (Ne.symm e)]; simp [h]
      have onward : ∀ (ws' : alloc.vec.Vec name.Text) (i' : Std.Usize) t t', segments.val[i.val]? = some t → ws'.val = ws.val ++ [t'] →
          t'.val = (if i.val = k.val then [Dash] else t.val) → i'.val = i.val + 1 → (i.val ≠ k.val → Segment t.val) →
          i'.val ≤ segments.val.length ∧ texts ws' = ((segments.val.map Slice.val).set k.val [Dash]).take i'.val ∧
            ∀ (i : Nat) t, i < i'.val → segments.val[i]? = some t → i ≠ k.val → Segment t.val := by
        intro ws' i' t t' at_ grown same e ok
        refine ⟨by have := (List.getElem?_eq_some_iff.mp at_).1; omega, ?_, fun j u lt hu ne => ?_⟩
        · rw [e, List.take_add_one, read t at_, texts, grown, List.map_append, Option.toList_some, ← inv, ← same]; rfl
        · by_cases j' : j = i.val
          · subst j'; rw [at_] at hu; cases hu; exact ok ne
          · exact fine j u (by omega) hu ne
      unfold request.candidates_loop0.body request.candidates_loop0_loop0 request.candidates_loop0_loop1
      simp only [core.slice.iter.iter_eq_ok, alloc.vec.Vec.deref_eq, bind_ok]
      places [two, three, ranges, every]
      all_goals try clear one two three ranges every
      · obtain rfl := ‹i = k›
        have lt : i.val < segments.val.length := ‹i < _›
        exact onward _ _ _ _ (List.getElem?_eq_getElem lt) (by assumption) (by rw [if_pos rfl]; rfl) (by assumption) (fun h => absurd rfl h)
      · have ne : i.val ≠ k.val := fun h => ‹¬ i = k› (UScalar.val_inj h)
        exact onward _ _ _ _ (by assumption) (by assumption) (by rw [if_neg ne]) (by assumption) (fun _ => (‹_ ↔ Segment _›).mp (by assumption))
      · rename segments.val[i.val]? = some _ => at_
        have bad : ∃ (i : Nat) (s : Bytes), (segments.val.map Slice.val)[i]? = some s ∧ i ≠ k.val ∧ ¬ Segment s :=
          ⟨i.val, _, by rw [List.getElem?_map, at_]; rfl, fun h => ‹¬ i = k› (UScalar.val_inj h), fun h => ‹¬ _ = true› ((‹_ ↔ Segment _›).mpr h)⟩
        simp only [Possible, if_pos bad]
      all_goals
        have over : ¬ i.val < segments.val.length := ‹¬ i < _›
        have all : texts ws = (segments.val.map Slice.val).set k.val [Dash] := by
          rw [inv, List.take_of_length_le (by omega)]
      · simpa using ‹List.isEmpty _ = true›
      all_goals
        have good : ¬ ∃ (i : Nat) (s : Bytes), (segments.val.map Slice.val)[i]? = some s ∧ i ≠ k.val ∧ ¬ Segment s := by
          rintro ⟨j, s, at_, ne, bad⟩
          rw [List.getElem?_map] at at_
          obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp at_
          exact bad (fine j t (by have := (List.getElem?_eq_some_iff.mp ht).1; omega) ht ne)
        rename Each _ _ _ => each
        have same : Widens (texts ws) k.val = Siblings (segments.val.map Slice.val) k.val := by rw [all]; rfl
        rw [same] at each
        simp only [Possible, if_neg good]
      · have none : ¬ ∃ p ∈ b.patterns.val, ∃ q, Siblings (segments.val.map Slice.val) k.val p q := by
          rintro ⟨p, hp, h⟩
          have len := each.1
          rw [show (_ : alloc.vec.Vec domain.Pattern).val.length = 0 from List.length_eq_zero_iff.mpr (List.isEmpty_iff.mp ‹List.isEmpty _ = true›), List.length_eq_zero_iff, List.filter_eq_nil_iff] at len
          exact len p hp (decide_eq_true h)
        exact ⟨_, rfl, by rw [if_neg none]; assumption⟩
      · have some : ∃ p ∈ b.patterns.val, ∃ q, Siblings (segments.val.map Slice.val) k.val p q := by
          refine Classical.byContradiction fun none => ?_
          have len := each.1
          rw [List.filter_eq_nil_iff.mpr fun p hp h => none ⟨p, hp, of_decide_eq_true h⟩] at len
          exact ‹¬ List.isEmpty _ = true› (by simpa using List.length_eq_zero_iff.mp len.symm)
        exact ⟨_, rfl, by rw [if_pos some]; exact each⟩)
    (alloc.vec.Vec.new _, ⟨0, by decide⟩) ⟨by simp, by simp [texts], by simp⟩
  exact walk

theorem resolve_name_any (b : descriptor.Binding) (s : name.Text) (aliases : Slice alias.Alias) :
    ⦃⌜True⌝⦄ request.resolve_name b s aliases ⦃⇓? r => ⌜
      if aliases.val = [] ∨ 256 < (cut Slash s.val).length then r.indirect = false ∧ Located b s.val r.address else
      let g := resolved aliases.val (cut Slash s.val)
      r.indirect = g.indirect ∧ match g.missing with
        | none => Located b (List.intercalate [Slash] g.segments) r.address
        | some k => Possible b g.segments k r.address⌝⦄ := by
  have one := parts_any
  have two := locate_any
  have three := resolve_any
  have four := join_any
  have five := candidates_any
  unfold request.resolve_name
  places [one, two, three, four, five]
  all_goals try intro told
  all_goals clear one two three four five
  all_goals rename texts _ = cut Slash s.val => pieces
  · rw [if_pos (.inl (List.isEmpty_iff.mp ‹_›))]; exact ⟨trivial, ‹_›⟩
  all_goals
    have long : ∀ (v : alloc.vec.Vec name.Text) c, alloc.vec.Vec.len v > (⟨256, c⟩ : Std.Usize) ↔ 256 < (texts v).length := by
      intro v c; rw [texts, List.length_map]; exact Iff.rfl
    simp +zetaDelta only [long] at *
  · rw [if_pos (.inr (by rw [← pieces]; assumption))]; exact ⟨trivial, ‹_›⟩
  all_goals
    rename _ ∧ _ ∧ _ => settled
    rename alias.Resolution => r
    rw [if_neg (by rintro (h | h); exact absurd (List.isEmpty_iff.mpr h) (by assumption); exact absurd h (by rw [← pieces]; assumption))]
    rw [show List.map Slice.val (alloc.vec.Vec.deref _).val = cut Slash s.val from pieces] at settled
    obtain ⟨e, ind, miss⟩ := settled
    refine ⟨ind, ?_⟩
    rw [← miss, ← e, ‹r.missing = _›]
  · rename name.Text => joined
    rename joined.val = _ => spelt
    rw [spelt] at *; assumption
  · assumption

/-! ## The parent of an address -/

/-- The pattern only a name itself binds. -/
def spelling (n : name.Name) : domain.Pattern :=
  ⟨⟨n.segments.val.map .Literal, by rw [List.length_map]; exact n.segments.bound⟩⟩

theorem binds_overlaps (p : domain.Pattern) (n : name.Name) : Binds p n ↔ Overlaps p (spelling n) := by
  unfold Binds Hierarchy.Reaches Overlaps spelling
  simp only [List.length_map, List.getElem_map, domain.Atom.Literal.injEq]
  constructor
  · rintro ⟨⟨_, all⟩, len⟩
    exact ⟨len.symm, fun i hp hq u v hu hv => by rw [← hv]; exact (all i hq hp u hu).symm⟩
  · rintro ⟨len, all⟩
    exact ⟨⟨by omega, fun i hi hj v hv => (all i hj hi v _ hv rfl).symm⟩, len.symm⟩

open Answer (Reaches.grow Reaches.skip take_more take_all) in
theorem parent_patterns_any (ps : Slice domain.Pattern) (regular : Regular ps.val) : ⦃⌜True⌝⦄ request.parent_patterns ps
    ⦃⇓? out => ⌜Answer.Reaches out.val ps.val⌝⦄ := by
  have parent : ∀ p, ⦃⌜True⌝⦄ descriptor.geometry.Pattern.parent p ⦃⇓? q => ⌜q.atoms.val = above p.atoms.val⌝⦄ := fun p =>
    partial_iff.mpr fun _ _ e => by rw [pattern_parent] at e; cases e; rfl
  have overlap : ∀ p q, ⦃⌜True⌝⦄ domain.Pattern.overlaps p q ⦃⇓? r => ⌜r = true ↔ Overlaps p q⌝⦄ := fun p q =>
    partial_iff.mpr fun _ _ e => by
      obtain ⟨b, run, means⟩ := Hierarchy.pattern_overlaps p q
      rw [run] at e; cases e; exact means
  have seen := fun (out : alloc.vec.Vec domain.Pattern) (p : domain.Pattern) => loop_partial
    (body := fun j => request.parent_patterns_loop0_loop0.body out p j)
    (fun _ => True) (fun r => r.1 = p ∧ (r.2 = true → ∃ q ∈ out.val, Overlaps q p))
    (by
      intro j _
      unfold request.parent_patterns_loop0_loop0.body
      places [overlap] <;> grind [→ List.mem_of_getElem?])
    ⟨0, by decide⟩ trivial
  have walk := loop_partial
    (body := fun (x : alloc.vec.Vec domain.Pattern × Std.Usize) => request.parent_patterns_loop0.body ps x.1 x.2)
    (fun x => Answer.Reaches x.1.val (ps.val.take x.2.val)) (fun out => Answer.Reaches out.val ps.val)
    (by
      rintro ⟨out, i⟩ ok
      dsimp only at ok ⊢
      unfold request.parent_patterns_loop0.body request.parent_patterns_loop0_loop0
      places [parent, seen]
      all_goals clear parent seen overlap
      case vc3.isFalse h => rwa [take_all (Nat.le_of_not_lt h)] at ok
      all_goals
        have turn := regular _ (List.mem_of_getElem? ‹ps.val[i.val]? = some _›)
        simp only [‹UScalar.val _ = i.val + 1›, take_more ‹ps.val[i.val]? = some _›]
      · obtain ⟨_, dup⟩ := ‹_ ∧ (_ → ∃ q, q ∈ out.val ∧ _)›
        obtain ⟨q, hq, twin⟩ := dup ‹_›
        exact ok.skip turn ‹_› hq twin
      · obtain ⟨same, _⟩ := ‹_ ∧ (_ → ∃ q, q ∈ out.val ∧ _)›
        have grown := ok.grow turn ‹_›
        rw [← same] at grown
        simpa only [‹_ = out.val ++ [_]›] using grown)
    (alloc.vec.Vec.new _, ⟨0, by decide⟩) ⟨by simp [Regular], by simp⟩
  exact walk

theorem parent_of_address_any (a : request.Address) (b : descriptor.Binding) (ps : Slice domain.Pattern) (reach : Answer.Reaches ps.val b.patterns.val) :
    ⦃⌜True⌝⦄ request.parent_of_address a ps ⦃⇓? r => ⌜Parent b.patterns.val a r⌝⦄ := by
  have parent : ∀ p, ⦃⌜True⌝⦄ descriptor.geometry.Pattern.parent p ⦃⇓? q => ⌜q.atoms.val = above p.atoms.val⌝⦄ := fun p =>
    partial_iff.mpr fun _ _ e => by rw [pattern_parent] at e; cases e; rfl
  have up : ∀ n, ⦃⌜True⌝⦄ name.Name.parent n ⦃⇓? q => ⌜q.segments.val = above n.segments.val⌝⦄ := fun n =>
    partial_iff.mpr fun _ _ e => by rw [nameParent] at e; cases e; rfl
  have binds := binds_any
  have placed := fun (n : name.Name) => loop_partial (body := fun it => request.parent_of_address_loop0.body n it)
    (fun it => (∃ p ∈ it.remaining, Binds p n) ↔ ∃ p ∈ ps.val, Binds p n)
    (fun r => if ∃ p ∈ ps.val, Binds p n then r = .Concrete n else r = .Unbound)
    (by
      intro it inv
      simp only [← inv]
      unfold request.parent_of_address_loop0.body
      places [binds]
      all_goals first
        | (have e := GuardsStand.finished ‹_› ‹_›; rw [e]; simp; done)
        | (have e := GuardsStand.advanced ‹_› ‹_›; simp only [e, List.mem_cons]; grind))
    ⟨ps.val⟩ Iff.rfl
  have lifted := fun (ranges : alloc.vec.Vec domain.Pattern) => loop_partial
    (body := fun (s : core.slice.iter.Iter domain.Pattern × alloc.vec.Vec domain.Pattern) => request.parent_of_address_loop1.body s.1 s.2)
    (fun s => ∃ before, ranges.val = before ++ s.1.remaining ∧ Each Up before s.2.val) (fun out => Each Up ranges.val out.val)
    (by
      rintro ⟨it, out⟩ ⟨before, split_, inv⟩
      dsimp only at split_ inv ⊢
      unfold request.parent_of_address_loop1.body
      places [parent]
      all_goals clear parent up binds placed
      · have e := GuardsStand.finished ‹_› ‹_›
        rw [e, List.append_nil] at split_; rw [split_]; exact inv
      · have e := GuardsStand.advanced ‹_› ‹_›
        refine ⟨before ++ [_], by rw [split_, e]; simp; rfl, ?_⟩
        rename _ = out.val ++ [_] => grown
        rw [grown]; exact Each.snoc inv ‹_›)
    (⟨ranges.val⟩, alloc.vec.Vec.new _) ⟨[], rfl, Each.nil⟩
  unfold request.parent_of_address request.parent_of_address_loop0 request.parent_of_address_loop1
  simp only [core.slice.iter.iter_eq_ok, alloc.vec.Vec.deref_eq, bind_ok]
  places [parent, up, placed, lifted]
  all_goals try intro told
  all_goals clear parent up binds placed lifted
  · refine ⟨_, ‹_ = above _›, ?_⟩
    have same : ∀ n, (∃ p ∈ ps.val, Binds p n) ↔ ∃ q ∈ b.patterns.val, ∃ u, Up q u ∧ Binds u n := fun n => by
      simp only [binds_overlaps]; exact reach.2 (spelling n)
    simpa only [same] using told
  · exact (if_pos (by rw [← ‹_ = above _›]; exact List.isEmpty_iff.mp ‹_›)).mpr rfl
  · refine (if_neg ?_).mpr ⟨_, ‹_ = above _›, rfl⟩
    rw [← ‹_ = above _›]; exact fun h => ‹¬ _ = true› (List.isEmpty_iff.mpr h)
  · exact ⟨_, rfl, ‹_›⟩

/-- `places`, leaving aside the bounds proved for checks too. -/
syntax "asks" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| asks) => `(tactic| asks [])
  | `(tactic| asks [$more,*]) => `(tactic|
    mvcgen [-Triple.add_spec, -Triple.sub_spec, -Triple.push_spec, -Triple.vec_index_spec, -Triple.slice_index_spec,
      -Triple.vec_index_mut_spec, -Triple.text_parse_spec, -Triple.split_at_spec, -RequestAddress.bind_one_spec, -RequestAddress.target_address_spec,
      -RequestAddress.resolve_name_spec, -RequestAddress.parent_patterns_spec, -RequestAddress.parent_of_address_spec,
      add_any, GuardsSplit.less_any, push_any, index_any, at_any, GuardsSplit.parse_any, DescriptorSize.split_any, $more,*])

/-- What a check reports before an upsert settles it. -/
theorem bind_one_any (m : request.Message) (b : descriptor.Binding) (regular : Regular b.patterns.val) (p : descriptor.Permission)
    (s : name.Text) (aliases : Slice alias.Alias) : ⦃⌜True⌝⦄ request.bind_one m b p s aliases
    ⦃⇓? c => ⌜Checks aliases.val (.named b p s.val) c ∧ c.reported = p.key⌝⦄ := by
  have one := resolve_name_any
  have two := parent_patterns_any b.patterns regular
  have three := fun a (ps : Slice domain.Pattern) => (partial_iff (Q := fun r => Answer.Reaches ps.val b.patterns.val → Parent b.patterns.val a r)).mpr
    fun t r e reach => of_ok (parent_of_address_any a b ps reach) t e
  -- What the binding makes of the name, once it is known where the name stands.
  have made : ∀ (l : request.Located) (a : request.Address), Targets b l.address a → _ → Checks aliases.val (.named b p s.val)
      { permission := p, target := b.target, reported := p.key, supplied := s, indirect := l.indirect, address := a } :=
    fun l a t h => ⟨rfl, rfl, rfl, l.address, t, h⟩
  unfold request.bind_one request.target_address
  simp only [alloc.vec.Vec.deref_eq]
  asks [one, two, three]
  all_goals clear one two three
  all_goals refine made _ _ ?_ (by assumption)
  all_goals simp only [Targets, ‹b.target = _›]
  · exact ⟨_, rfl, rfl⟩
  · rename _ → Parent _ _ _ => settled
    exact settled ‹_›

theorem collect_permission_any (m : request.Message) (b : descriptor.Binding) (regular : Regular b.patterns.val) (p : descriptor.Permission)
    (aliases : Slice alias.Alias) : ⦃⌜True⌝⦄ request.collect_permission m b p aliases
    ⦃⇓? c => ⌜Checks aliases.val (direct m b p) c ∧ c.reported = p.key⌝⦄ := by
  have one := bind_one_any m b regular
  have two := PlanItems.or_empty_any m
  unfold request.collect_permission
  asks [one, two]
  all_goals clear one two
  · simp only [direct, pathOf, ‹b.target = _›]
    exact ⟨rfl, rfl, rfl, rfl, _, rfl, rfl⟩
  all_goals
    rename _ = supplied m _ _ => read
    rw [read]
    simp only [direct, pathOf, ‹b.target = _›]
    exact fun made told => ⟨made, told⟩

end AuthzProof.PlanAddress
