module
public import AuthzProof.GrantRules
public import AuthzProof.AnswerRows

/-! The library decides what a subject can name exactly as `Nameable` says (§3.6). -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
open core.slice.iter (Iter)
open scoped Classical
set_option linter.deprecated.syntax false
namespace AuthzProof.Grants
open Triple RequestTree
open Scan (First)
open Hierarchy Selection Expansion Assignments
open Answer (Seeks seek_any lawful)
attribute [local spec 1] RequestTree.any

/-! ## Geometry -/

theorem covers_spec (a b) : ⦃⌜True⌝⦄ name.Name.covers a b ⦃⇓? r => ⌜r = true ↔ Covers a b⌝⦄ := lawful (prefixTest a b)
theorem member_spec (p n who) : ⦃⌜True⌝⦄ policy.expand.Policy.member p who n ⦃⇓? r => ⌜r = true ↔ Member p n who⌝⦄ :=
  lawful (member p n who)
theorem matches_spec (p g k) : ⦃⌜True⌝⦄ policy.expand.Policy.matches p g k ⦃⇓? r => ⌜r = true ↔ Selected p g k⌝⦄ :=
  lawful (Selection.grant p g k)
@[local simp, local grind =] theorem same_iff {a b : name.Name} : a.segments.val = b.segments.val ↔ a = b := ⟨Answer.name_same, fun h => h ▸ rfl⟩
theorem effect_spec (a b : policy.Effect) : ⦃⌜True⌝⦄ policy.Effect.Insts.CoreCmpPartialEqEffect.eq a b ⦃⇓? r => ⌜r = true ↔ a = b⌝⦄ :=
  partial_iff.mpr fun _ _ e => by cases a <;> cases b <;> cases e <;> simp [policy.Effect.read_discriminant]
theorem not_forbid {e : policy.Effect} : ¬ e = .Forbid ↔ e = .Permit := by cases e <;> simp
theorem set_of {α : Type} {x : Option α} (h : core.option.Option.is_some x = true) : x ≠ none := by cases x <;> simp_all [core.option.Option.is_some]
theorem unset_of {α : Type} {x : Option α} (h : ¬ core.option.Option.is_some x = true) : x = none := by
  cases x <;> simp_all [core.option.Option.is_some]
theorem standard_spec (a b : descriptor.Standard) :
    ⦃⌜True⌝⦄ core.cmp.PartialEq.ne.trait_default descriptor.Standard.Insts.CoreCmpPartialEqStandard a b ⦃⇓? r => ⌜r = true ↔ a ≠ b⌝⦄ :=
  partial_iff.mpr fun _ _ e => by cases a <;> cases b <;> cases e <;> simp [descriptor.Standard.read_discriminant]
theorem usize_eq (i j : Std.Usize) : i = j ↔ i.val = j.val := ⟨congrArg _, UScalar.val_inj⟩
theorem is_resource_spec (c n) : ⦃⌜True⌝⦄ descriptor.Catalog.is_resource c n ⦃⇓? r => ⌜r = true ↔ IsResource c n⌝⦄ :=
  lawful (catalog_is_resource c n)

theorem reaches_iff {p : domain.Pattern} {s : name.Name} : Reaches p s ↔ s.segments.val.length ≤ p.atoms.val.length ∧
    ∀ (i : Nat) (v w : name.Text), p.atoms.val[i]? = some (.Literal v) → s.segments.val[i]? = some w → v = w := by
  simp only [Reaches, List.getElem?_eq_some_iff]
  constructor
  · rintro ⟨a, h⟩; refine ⟨a, ?_⟩; rintro i v w ⟨hp, e⟩ ⟨hs, rfl⟩; exact (h i hs hp v e).symm
  · rintro ⟨a, h⟩; exact ⟨a, fun i hs hp v e => (h i v _ ⟨hp, e⟩ ⟨hs, rfl⟩).symm⟩

theorem beneath_iff {p : domain.Pattern} {s : name.Name} : Beneath p s ↔ p.atoms.val.length < s.segments.val.length ∧
    ∀ (i : Nat) (v w : name.Text), p.atoms.val[i]? = some (.Literal v) → s.segments.val[i]? = some w → v = w := by
  simp only [Beneath, List.getElem?_eq_some_iff]
  constructor
  · rintro ⟨a, h⟩; refine ⟨a, ?_⟩; rintro i v w ⟨hp, e⟩ ⟨hs, rfl⟩; exact h i hp hs v e
  · rintro ⟨a, h⟩; exact ⟨a, fun i hp hs v e => h i v _ ⟨hp, e⟩ ⟨hs, rfl⟩⟩

theorem covered_spec (p s) : ⦃⌜True⌝⦄ policy.expand.covered_by_pattern p s ⦃⇓? b => ⌜b = true ↔ Reaches p s⌝⦄ := by
  have walk := loop_partial (body := fun i => policy.expand.covered_by_pattern_loop.body p.atoms s i)
    (fun i => ∀ j < i.val, ∀ v w : name.Text, p.atoms.val[j]? = some (.Literal v) → s.segments.val[j]? = some w → v = w)
    (fun b => b = true ↔ ∀ (i : Nat) (v w : name.Text), p.atoms.val[i]? = some (.Literal v) → s.segments.val[i]? = some w → v = w)
    (by
      intro i ok
      unfold policy.expand.covered_by_pattern_loop.body
      returned <;> grind)
  unfold policy.expand.covered_by_pattern policy.expand.covered_by_pattern_loop
  returned [walk] <;> grind [reaches_iff]

theorem below_spec (p s) : ⦃⌜True⌝⦄ policy.expand.below_pattern p s ⦃⇓? b => ⌜b = true ↔ Beneath p s⌝⦄ := by
  have walk := fun long : p.atoms.val.length < s.segments.val.length => loop_partial (body := fun i => policy.expand.below_pattern_loop.body p.atoms s i)
    (fun i => ∀ j < i.val, ∀ v w : name.Text, p.atoms.val[j]? = some (.Literal v) → s.segments.val[j]? = some w → v = w)
    (fun b => b = true ↔ ∀ (i : Nat) (v w : name.Text), p.atoms.val[i]? = some (.Literal v) → s.segments.val[i]? = some w → v = w)
    (by
      intro i ok
      unfold policy.expand.below_pattern_loop.body
      returned <;> grind)
  unfold policy.expand.below_pattern policy.expand.below_pattern_loop
  by_cases long : p.atoms.val.length < s.segments.val.length
  · have walk := walk long
    returned [walk] <;> grind [beneath_iff]
  · returned <;> grind [beneath_iff]

theorem store_below_spec (p s) : ⦃⌜True⌝⦄ store.pattern_below p s ⦃⇓? b => ⌜b = true ↔ Beneath p s⌝⦄ := by
  have walk := fun long : p.atoms.val.length < s.segments.val.length => loop_partial (body := fun i => store.pattern_below_loop.body p.atoms s i)
    (fun i => ∀ j < i.val, ∀ v w : name.Text, p.atoms.val[j]? = some (.Literal v) → s.segments.val[j]? = some w → v = w)
    (fun b => b = true ↔ ∀ (i : Nat) (v w : name.Text), p.atoms.val[i]? = some (.Literal v) → s.segments.val[i]? = some w → v = w)
    (by
      intro i ok
      unfold store.pattern_below_loop.body
      returned <;> grind)
  unfold store.pattern_below store.pattern_below_loop
  by_cases long : p.atoms.val.length < s.segments.val.length
  · have walk := walk long
    returned [walk] <;> grind [beneath_iff]
  · returned <;> grind [beneath_iff]

theorem binds_spec (p s) : ⦃⌜True⌝⦄ policy.expand.pattern_matches_name p s ⦃⇓? b => ⌜b = true ↔ Binds p s⌝⦄ := by
  unfold policy.expand.pattern_matches_name
  returned [covered_spec] <;> simp only [Binds, usize_eq] at * <;> grind

/-! ## Scans -/

/-- A search whose steps may use that they stay inside the list. -/
theorem find {α : Type} (P : α → Prop) {body : Iter α → Aeneas.Bounded.Result (ControlFlow (Iter α) Bool)} (xs : List α)
    (step : ∀ it : Iter α, (∀ x ∈ it.remaining, x ∈ xs) →
      ⦃⌜True⌝⦄ body it ⦃⇓? r => ⌜Seeks P it (· = false) (fun _ b => b = true) r⌝⦄) :
    ⦃⌜True⌝⦄ loop body ⟨xs⟩ ⦃⇓? b => ⌜b = true ↔ ∃ x ∈ xs, P x⌝⦄ := by
  refine loop_partial (fun i : Iter α => ∃ before, xs = before ++ i.remaining ∧ ∀ x ∈ before, ¬ P x) _ ?_ ⟨xs⟩ ⟨[], rfl, by simp⟩
  rintro i ⟨before, e, miss⟩
  refine partial_iff.mpr fun _ r h => ?_
  have s := of_ok (step i fun x m => e ▸ List.mem_append_right _ m) trivial h
  cases r with
  | cont i' =>
    obtain ⟨x, h, no⟩ := s
    exact ⟨before ++ [x], by simp [e, h], by simpa [or_imp, forall_and] using ⟨miss, no⟩⟩
  | done b =>
    rcases s with ⟨stop, rfl⟩ | ⟨x, rest, stop, p, rfl⟩
    · rw [stop, List.append_nil] at e; simpa [e] using miss
    · simpa using ⟨x, e ▸ List.mem_append_right _ (stop ▸ List.mem_cons_self ..), p⟩

theorem contains_spec (xs : Slice name.Name) (n) : ⦃⌜True⌝⦄ policy.expand.contains_name xs n ⦃⇓? b => ⌜b = true ↔ n ∈ xs.val⌝⦄ := by
  have walk := fun xs => seek_any (· = n) (body := fun it => policy.expand.contains_name_loop.body n it)
    (by intro it; unfold policy.expand.contains_name_loop.body; returned; stepped) xs
  unfold policy.expand.contains_name policy.expand.contains_name_loop
  simp only [core.slice.iter.into_iter_eq_ok, bind_ok]
  returned [walk]; simp_all

theorem bound_at_spec (xs : Slice domain.Pattern) (n) : ⦃⌜True⌝⦄ policy.expand.patterns_match_name xs n
    ⦃⇓? b => ⌜b = true ↔ ∃ q ∈ xs.val, Binds q n⌝⦄ := by
  have walk := fun xs => seek_any (Binds · n) (body := fun it => policy.expand.patterns_match_name_loop.body n it)
    (by intro it; unfold policy.expand.patterns_match_name_loop.body; returned [binds_spec]; stepped) xs
  unfold policy.expand.patterns_match_name policy.expand.patterns_match_name_loop
  simp only [core.slice.iter.into_iter_eq_ok, core.slice.iter.iter_eq_ok, bind_ok]
  exact walk _

theorem reached_spec (xs : Slice domain.Pattern) (n) : ⦃⌜True⌝⦄ policy.expand.any_pattern_covers xs n
    ⦃⇓? b => ⌜b = true ↔ ∃ q ∈ xs.val, Reaches q n⌝⦄ := by
  have walk := fun xs => seek_any (Reaches · n) (body := fun it => policy.expand.any_pattern_covers_loop.body n it)
    (by intro it; unfold policy.expand.any_pattern_covers_loop.body; returned [covered_spec]; stepped) xs
  unfold policy.expand.any_pattern_covers policy.expand.any_pattern_covers_loop
  simp only [core.slice.iter.iter_eq_ok, bind_ok]
  exact walk _

theorem crosses_spec (p key n e) : ⦃⌜True⌝⦄ store.is_private_rule p key n e
    ⦃⇓? b => ⌜b = true ↔ e = true ∨ Crosses p key n⌝⦄ := by
  have walk := fun xs => seek_any (fun b : store.Boundary => b.key = key ∧ Beneath b.level n)
    (body := fun it => store.is_private_rule_loop.body key n it)
    (by intro it; unfold store.is_private_rule_loop.body; returned [store_below_spec]; stepped) xs
  unfold store.is_private_rule store.is_private_rule_loop
  simp only [core.slice.iter.iter_eq_ok, bind_ok]
  returned [walk] <;> simp_all [Crosses]

theorem beneath_boundary_spec (p key n) : ⦃⌜True⌝⦄ policy.expand.Policy.below_boundary p key n
    ⦃⇓? b => ⌜b = true ↔ Crosses p key n⌝⦄ := by
  have walk := fun xs => seek_any (fun b : store.Boundary => b.key = key ∧ Beneath b.level n)
    (body := fun it => policy.expand.Policy.below_boundary_loop.body key n it)
    (by intro it; unfold policy.expand.Policy.below_boundary_loop.body; returned [below_spec]; stepped) xs
  unfold policy.expand.Policy.below_boundary policy.expand.Policy.below_boundary_loop
  simp only [core.slice.iter.iter_eq_ok, bind_ok]
  exact walk _

theorem capable_spec (p key n) : ⦃⌜True⌝⦄ policy.expand.Policy.private_capable p key n
    ⦃⇓? b => ⌜b = true ↔ MayBePrivate p key n⌝⦄ := by
  have walk := fun xs => seek_any (fun b : store.Boundary => b.key = key ∧ Reaches b.level n)
    (body := fun it => policy.expand.Policy.private_capable_loop.body key n it)
    (by intro it; unfold policy.expand.Policy.private_capable_loop.body; returned [covered_spec]; stepped) xs
  unfold policy.expand.Policy.private_capable policy.expand.Policy.private_capable_loop
  simp only [core.slice.iter.iter_eq_ok, bind_ok]
  exact walk _

/-! ## Evidence -/

theorem permitted_spec (p g k cred) : ⦃⌜True⌝⦄ policy.expand.Policy.permitted p g k cred
    ⦃⇓? r => ⌜r = .Ok true ↔ Kept p g cred k ∧ ¬ Conflict p g cred k⌝⦄ := by
  refine partial_iff.mpr fun _ r e => ?_
  rcases attenuation key_reaches p g k cred with ⟨a, h⟩ | ⟨a, h⟩ | ⟨a, b, h⟩ <;> cases h.symm.trans e
  · simp [a]
  · simp [a]
  · simp [a, b]

theorem descends_spec (a b) : ⦃⌜True⌝⦄ policy.expand.strict_descendant a b ⦃⇓? r => ⌜r = true ↔ Covers a b ∧ a ≠ b⌝⦄ := by
  unfold policy.expand.strict_descendant policy.expand.same_name
  returned [covers_spec] <;> simp_all

theorem attests_spec (p a k candidate) (visible : Slice name.Name) :
    ⦃⌜True⌝⦄ policy.expand.Policy.proves_read p a k candidate visible
    ⦃⇓? b => ⌜b = true ↔ Attests p (· ∈ visible.val) candidate k a⌝⦄ := by
  unfold policy.expand.Policy.proves_read policy.expand.Policy.is_private_rule_for_key
  returned [crosses_spec, permitted_spec, descends_spec, contains_spec] <;> simp_all +zetaDelta [Attests, is_some_eq] <;> grind

theorem subject_member_spec (p s r) : ⦃⌜True⌝⦄ policy.expand.Policy.subject_member p s r ⦃⇓? b => ⌜b = true ↔ Member p s r⌝⦄ := by
  have walk := fun g xs => seek_any (fun m : store.Membership => m.group = g ∧ m.subject = s)
    (body := fun it => policy.expand.Policy.group_contains_loop.body g s it)
    (by intro it; unfold policy.expand.Policy.group_contains_loop.body; returned; stepped) xs
  unfold policy.expand.Policy.subject_member policy.expand.Policy.group_contains policy.expand.Policy.group_contains_loop
  simp only [core.slice.iter.iter_eq_ok, bind_ok]
  returned [walk] <;> simp_all [Member]

theorem holds_spec (p : store.Policy) (subject candidate target k) (visible : Slice name.Name) :
    ⦃⌜True⌝⦄ policy.expand.Policy.requirement_readable p subject candidate target k visible
    ⦃⇓? b => ⌜b = true ↔ Holds p subject (· ∈ visible.val) candidate k target⌝⦄ := by
  have walk := loop_partial (body := fun (x : Iter store.Assignment × Bool) =>
      policy.expand.Policy.requirement_readable_loop.body p.roles p.bindings p.memberships p.boundaries p.visible_parents p.ceilings
        p.as_written_types subject candidate target k visible x.1 x.2)
    (fun x => ∃ before, p.bindings.val = before ++ x.1.remaining ∧
      (∀ a ∈ before, Applies p subject k target a → a.grant.effect = .Permit) ∧
      (x.2 = true ↔ ∃ a ∈ before, Applies p subject k target a ∧ Attests p (· ∈ visible.val) candidate k a))
    (fun b => b = true ↔ Holds p subject (· ∈ visible.val) candidate k target)
    (by
      rintro ⟨it, permit⟩ ⟨before, all, fine, some'⟩
      dsimp only at all some' ⊢
      unfold policy.expand.Policy.requirement_readable_loop.body
      returned [subject_member_spec, covers_spec, matches_spec, effect_spec, attests_spec]
      all_goals first
        | (have e := Answer.Next.last ‹_› ‹_›
           rw [e, List.append_nil] at all
           rw [some', Holds, all]; exact ⟨fun h => ⟨h, fine⟩, And.left⟩)
        | (have e := Answer.Next.more ‹_› ‹_›
           rw [e] at all
           first
           | (simp only [Bool.false_eq_true, false_iff]
              intro h
              have := h.2 _ (all ▸ List.mem_append_right _ (List.mem_cons_self ..)) ⟨by simp_all, by simp_all, by simp_all⟩
              simp_all; done)
           | (refine ⟨before ++ [_], by rw [all]; exact (List.append_assoc _ [_] _).symm, ?_, ?_⟩
              · simp only [List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq]
                refine ⟨fine, fun ap => ?_⟩
                first
                | (refine not_forbid.mp ?_; simp_all; done)
                | (simp_all [Applies]; done)
              · simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left, ← some']
                simp_all [Applies])))
  unfold policy.expand.Policy.requirement_readable policy.expand.Policy.requirement_readable_loop
  simp only [core.slice.iter.iter_eq_ok, bind_ok]
  exact walk _ ⟨[], rfl, by simp, by simp⟩

/-! ## Reads -/

theorem Parent.unique {n m m' : name.Name} (h : Parent n m) (h' : Parent n m') : m = m' := Answer.name_same (h.trans h'.symm)

theorem ReadTarget.unique {t n a b} (h : ReadTarget t n a) (h' : ReadTarget t n b) : a = b := by
  cases t <;> simp only [ReadTarget] at h h'
  · exact Answer.name_same (h.trans h'.symm)
  · exact h.trans h'.symm
  · exact h.unique h'
  · exact h.unique h'

theorem parent_spec (n) : ⦃⌜True⌝⦄ name.Name.parent n ⦃⇓? m => ⌜Parent n m⌝⦄ :=
  partial_iff.mpr fun _ _ e => by cases (nameParent n).symm.trans e; rfl

theorem read_target_spec (r : descriptor.Requirement) (n) : ⦃⌜True⌝⦄ policy.expand.Policy.read_target r n
    ⦃⇓? t => ⌜ReadTarget r.binding.target n t⌝⦄ := by
  unfold policy.expand.Policy.read_target
  refine partial_iff.mpr fun _ t e => ?_
  cases h : r.binding.target <;> rw [h] at e <;> simp only [ReadTarget]
  · cases e; rfl
  · cases (nameClone n).symm.trans e; rfl
  · exact of_ok (parent_spec n) trivial e
  · exact of_ok (parent_spec n) trivial e

theorem targets_iff {b : descriptor.Binding} {n} : Targets b n ↔ Answer.Names b n := by
  unfold Targets Answer.Names
  refine exists_congr fun q => and_congr_right fun _ => exists_congr fun p => and_congr_left fun _ => ?_
  unfold Answer.Case.Site ParentRange
  cases b.target <;> first | rfl | (unfold Answer.above; rfl)

theorem targets_spec (b : descriptor.Binding) (n) (regular : Alternation.Regular b.patterns.val) :
    ⦃⌜True⌝⦄ policy.expand.binding_matches_target b n ⦃⇓? r => ⌜r = true ↔ Targets b n⌝⦄ := by
  have walk := fun xs => seek_any (Binds · n) (body := fun it => policy.expand.binding_matches_target_loop.body n it)
    (by intro it; unfold policy.expand.binding_matches_target_loop.body; returned [binds_spec]; stepped) xs
  unfold policy.expand.binding_matches_target policy.expand.binding_matches_target_loop
  simp only [core.slice.iter.iter_eq_ok]
  returned [Answer.names_spec, walk]
  rw [targets_iff]
  rename_i v named b
  exact fun h => h.trans (named regular n)

theorem lookup_spec (c : descriptor.Catalog) (n) : ⦃⌜True⌝⦄ policy.expand.Catalog.lookup_key c n
    ⦃⇓? o => ⌜Scan.Lookup (fun k : descriptor.Key => k.permission.key = n) c.keys.val o⌝⦄ := by
  have walk := fun xs => Answer.seek (fun k : descriptor.Key => k.permission.key = n)
    (body := fun it => policy.expand.Catalog.lookup_key_loop.body n it) (last := (· = none)) (hit := fun k o => o = some k)
    (by intro it; unfold policy.expand.Catalog.lookup_key_loop.body; returned; stepped) ⟨xs⟩
  unfold policy.expand.Catalog.lookup_key policy.expand.Catalog.lookup_key_loop descriptor.Catalog.impl.keys
  simp only [core.slice.iter.into_iter_eq_ok, core.slice.iter.iter_eq_ok, bind_ok]
  returned [walk]
  rintro (⟨no, rfl⟩ | ⟨k, f, rfl⟩)
  · simpa [Scan.Lookup] using no
  · exact f

section
variable (p : store.Policy) (c : descriptor.Catalog) (subject : name.Text) (candidate : name.Name) (visible : Slice name.Name)

theorem invokes_spec (m : descriptor.Method) (regular : ∀ r ∈ m.requirements.val, Alternation.Regular r.binding.patterns.val) :
    ⦃⌜True⌝⦄ policy.expand.Policy.method_observes_read p c subject candidate m visible
    ⦃⇓? b => ⌜m.disposition = .Requirements → m.item_filter = none → m.batch = none →
      (b = true ↔ Invokes p c subject (· ∈ visible.val) candidate m)⌝⦄ := by
  let Open (r : descriptor.Requirement) : Prop := ∃ key, First (fun k => k.permission.key = r.permission.key) c.keys.val key ∧
    ∃ target, ReadTarget r.binding.target candidate target ∧ Targets r.binding target ∧
      Holds p subject (· ∈ visible.val) candidate key target
  have closed {r} (f : ∀ key, First (fun k : descriptor.Key => k.permission.key = r.permission.key) c.keys.val key →
      ∀ t, ReadTarget r.binding.target candidate t → Targets r.binding t → ¬ Holds p subject (· ∈ visible.val) candidate key t) :
      ¬ Open r := fun ⟨k, hk, t, ht, a, b⟩ => f k hk t ht a b
  have walk := loop_partial (body := fun (x : Iter descriptor.Requirement × Bool) =>
      policy.expand.Policy.method_observes_read_loop.body p c subject candidate visible x.1 x.2)
    (fun x => ∃ before, m.requirements.val = before ++ x.1.remaining ∧ (∀ r ∈ before, r.condition = none → Open r) ∧
      (x.2 = true ↔ ∃ r ∈ before, r.condition = none))
    (fun b => b = true ↔ (∃ r ∈ m.requirements.val, r.condition = none) ∧ ∀ r ∈ m.requirements.val, r.condition = none → Open r)
    (by
      rintro ⟨it, proved⟩ ⟨before, all, fine, some'⟩
      dsimp only at all some' ⊢
      unfold policy.expand.Policy.method_observes_read_loop.body
      have reg : ∀ r ∈ it.remaining, ∀ t, ⦃⌜True⌝⦄ policy.expand.binding_matches_target r.binding t ⦃⇓? b => ⌜b = true ↔ Targets r.binding t⌝⦄ :=
        fun r hr t => targets_spec _ t (regular r (all ▸ List.mem_append_right _ hr))
      have reg' : ∀ (b : descriptor.Binding) t, ⦃⌜True⌝⦄ policy.expand.binding_matches_target b t
          ⦃⇓? r => ⌜(∃ q ∈ it.remaining, q.binding = b) → (r = true ↔ Targets b t)⌝⦄ := fun b t =>
        partial_iff.mpr fun _ r e => by rintro ⟨q, hq, rfl⟩; exact of_ok (reg q hq t) trivial e
      returned [lookup_spec, read_target_spec, reg', holds_spec]
      all_goals first
        | (have e := Answer.Next.last ‹_› ‹_›
           rw [e, List.append_nil] at all
           rw [some', all]; exact ⟨fun h => ⟨h, fine⟩, And.left⟩)
        | (have e := Answer.Next.more ‹_› ‹_›
           rw [e] at all
           have here : (_ : descriptor.Requirement) ∈ it.remaining := e ▸ List.mem_cons_self ..
           first
           | (have set := set_of (x := (_ : descriptor.Requirement).condition) ‹_›
              refine ⟨before ++ [_], by rw [all]; exact (List.append_assoc _ [_] _).symm, ?_, ?_⟩
              · simp only [List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq]
                exact ⟨fine, fun no => (set no).elim⟩
              · simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left, ← some', set, or_false])
           | (have plain := unset_of (x := (_ : descriptor.Requirement).condition) ‹_›
              have back : ¬ Open _ → ¬ ((∃ r ∈ m.requirements.val, r.condition = none) ∧ ∀ r ∈ m.requirements.val, r.condition = none → Open r) :=
                fun no h => no (h.2 _ (all ▸ List.mem_append_right _ (List.mem_cons_self ..)) plain)
              first
              | (have none' := ‹Scan.Lookup _ _ none›
                 exact ⟨nofun, fun h => (back (closed fun key f _ _ _ _ => none' key f.mem f.1) h).elim⟩)
              | (have look := ‹Scan.Lookup _ _ (some _)›
                 change First (fun k => k.permission.key = _) c.keys.val _ at look
                 have rt := ‹ReadTarget _ _ _›
                 have tg := ‹(∃ q, q ∈ it.remaining ∧ q.binding = _) → (_ ↔ Targets _ _)›
                 have tg := tg ⟨_, here, rfl⟩
                 first
                 | (have no := ‹¬ _ = true›
                    have tg' := mt tg.mpr no
                    exact ⟨nofun, fun h => (back (closed fun key f t rt' tg'' _ => tg' (rt.unique rt' ▸ tg'')) h).elim⟩)
                 | (have hd := ‹_ ↔ Holds _ _ _ _ _ _›
                    first
                    | (have opens : Open _ := ⟨_, look, _, rt, tg.mp ‹_›, hd.mp ‹_›⟩
                       refine ⟨before ++ [_], by rw [all]; exact (List.append_assoc _ [_] _).symm, ?_, ?_⟩
                       · simp only [List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq]
                         exact ⟨fine, fun _ => opens⟩
                       · exact ⟨fun _ => ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl), plain⟩, fun _ => by trivial⟩)
                    | (have no' := mt hd.mpr ‹_›
                       refine ⟨nofun, fun h => (back (closed fun key f t rt' tg'' hold => no' ?_) h).elim⟩
                       cases rt.unique rt'; cases look.unique f; exact hold))))))
  unfold policy.expand.Policy.method_observes_read policy.expand.Policy.method_observes_read_loop
  simp only [core.slice.iter.iter_eq_ok, bind_ok]
  refine partial_iff.mpr fun _ b e d f g => ?_
  rw [of_ok (walk _ ⟨[], rfl, by simp, by simp⟩) trivial e]
  simp only [Invokes, d, f, g, true_and]; rfl
end

/-! ## What the subject can name -/

/-- Only names strictly above count as evidence, so it is enough to know those. -/
theorem Reveals.narrow {p c subject n} {known known' : name.Name → Prop} (h : Reveals p c subject known n)
    (sub : ∀ m, Covers m n → m ≠ n → known m → known' m) : Reveals p c subject known' n := by
  rcases h with h | h | ⟨res, r, hr, q, m, hm, a, e1, e2, e3, d, f, g, u, all⟩ | ⟨res, odd, r, m, par, k⟩
  · exact .inl h
  · exact .inr (.inl h)
  · refine .inr (.inr (.inl ⟨res, r, hr, q, m, hm, a, e1, e2, e3, d, f, g, u, fun r hr hc => ?_⟩))
    obtain ⟨key, f, t, rt, tg, ⟨x, hx, ap, a1, a2, a3, a4, a5, a6, a7⟩, no⟩ := all r hr hc
    exact ⟨key, f, t, rt, tg, ⟨x, hx, ap, a1, a2, a3, a4, a5, a6, fun g e => by
      obtain ⟨b1, b2, b3⟩ := a7 g e; exact ⟨b1, b2, sub _ b1 b2 b3⟩⟩, no⟩
  · refine .inr (.inr (.inr ⟨res, odd, r, m, par, sub m (by unfold Covers; rw [show m.segments.val = _ from par]; exact List.take_prefix ..) ?_ k⟩))
    rintro rfl
    have := congrArg List.length par
    rw [List.length_take] at this; split at this <;> omega

theorem nameable_iff {p c subject n} : Nameable p c subject n ↔
    n.segments.val = [] ∨ Reveals p c subject (Nameable p c subject) n := by
  constructor
  · rintro (h | ⟨known, sub, h⟩)
    · exact .inl h
    · exact .inr (h.narrow fun m _ _ k => sub m k)
  · rintro (h | h)
    · exact .root h
    · exact .step _ (fun _ h => h) h

section
variable (p : store.Policy) (c : descriptor.Catalog) (subject : name.Text)
  (regular : ∀ m ∈ c.methods.val, ∀ r ∈ m.requirements.val, Alternation.Regular r.binding.patterns.val)
include regular

theorem observes_spec (candidate) (visible : Slice name.Name) : ⦃⌜True⌝⦄ policy.expand.Policy.observed_read p c subject candidate visible
    ⦃⇓? b => ⌜b = true ↔ Observes p c subject (· ∈ visible.val) candidate⌝⦄ := by
  have one := fun ty op => find (fun m : descriptor.Method => ∃ a, m.address = some a ∧ a.resource_type = ty ∧ a.operation = op ∧
      Invokes p c subject (· ∈ visible.val) candidate m) c.methods.val
    (body := fun it => policy.expand.Policy.any_read_method_allowed_loop.body p c subject candidate ty op visible it)
    (by
      intro it inside
      unfold policy.expand.Policy.any_read_method_allowed_loop.body
      have reads : ∀ m, ⦃⌜True⌝⦄ policy.expand.Policy.method_observes_read p c subject candidate m visible
          ⦃⇓? b => ⌜∀ m' ∈ it.remaining, m'.disposition = .Requirements → m = { m' with disposition := .Requirements } →
            m'.item_filter = none → m'.batch = none → (b = true ↔ Invokes p c subject (· ∈ visible.val) candidate m')⌝⦄ := fun m =>
        partial_iff.mpr fun _ b e m' hm d same => by
          have same : m = m' := by rw [same, ← d]
          subst same; exact of_ok (invokes_spec p c subject candidate visible m (regular m (inside m hm))) trivial e d
      returned [reads, standard_spec]
      all_goals first
        | exact .inl ⟨Answer.Next.last ‹_› ‹_›, rfl⟩
        | (have e := Answer.Next.more ‹_› ‹_›
           refine ⟨_, e, ?_⟩
           rintro ⟨a, at', ty', op', d, f, b, u⟩
           simp_all +zetaDelta [is_some_eq]; done)
        | (have e := Answer.Next.more ‹_› ‹_›
           have all := ‹∀ m' ∈ it.remaining, m'.disposition = .Requirements → _ = { m' with disposition := .Requirements } → m'.item_filter = none →
             m'.batch = none → (_ = true ↔ Invokes p c subject (· ∈ visible.val) candidate m')›
           have all := all _ (e ▸ List.mem_cons_self ..) ‹_› rfl (unset_of ‹_›) (unset_of ‹_›)
           first
           | (refine .inr ⟨_, _, e, ⟨_, ‹_›, ?_, ?_, all.mp ‹_›⟩, rfl⟩ <;> simp_all; done)
           | (refine ⟨_, e, ?_⟩
              rintro ⟨a, at', ty', op', u⟩
              exact absurd (all.mpr u) ‹_›)))
  have type : ∀ ty, ⦃⌜True⌝⦄ policy.expand.Policy.type_read_allowed p c subject candidate ty visible
      ⦃⇓? b => ⌜b = true ↔ ∃ m ∈ c.methods.val, ∃ a, m.address = some a ∧ a.resource_type = ty ∧
        (a.operation = .Get ∨ a.operation = .List) ∧ Invokes p c subject (· ∈ visible.val) candidate m⌝⦄ := fun ty => by
    unfold policy.expand.Policy.type_read_allowed policy.expand.Policy.any_read_method_allowed
      policy.expand.Policy.any_read_method_allowed_loop descriptor.Catalog.impl.methods
    simp only [core.slice.iter.into_iter_eq_ok, alloc.vec.Vec.deref_eq, bind_ok]
    returned [one] <;> grind
  have type : ∀ c' ty, ⦃⌜True⌝⦄ policy.expand.Policy.type_read_allowed p c' subject candidate ty visible
      ⦃⇓? b => ⌜c' = c → (b = true ↔ ∃ m ∈ c.methods.val, ∃ a, m.address = some a ∧ a.resource_type = ty ∧
        (a.operation = .Get ∨ a.operation = .List) ∧ Invokes p c subject (· ∈ visible.val) candidate m)⌝⦄ := fun c' ty =>
    partial_iff.mpr fun _ _ e same => by subst same; exact of_ok (type ty) trivial e
  have walk := fun xs => seek_any (fun r : descriptor.Resource => (∃ q ∈ r.patterns.val, Binds q candidate) ∧
      ∃ m ∈ c.methods.val, ∃ a, m.address = some a ∧ a.resource_type = r.resource_type ∧
        (a.operation = .Get ∨ a.operation = .List) ∧ Invokes p c subject (· ∈ visible.val) candidate m)
    (body := fun it => policy.expand.Policy.observed_read_loop.body p c.service c.resources c.methods c.keys c.schema subject candidate visible it)
    (by
      intro it; unfold policy.expand.Policy.observed_read_loop.body policy.expand.resource_patterns_match
      returned [bound_at_spec, type] <;> (try have read := ‹_ = c → _› rfl) <;> stepped) xs
  unfold policy.expand.Policy.observed_read policy.expand.Policy.observed_read_loop
  simp only [core.slice.iter.iter_eq_ok, bind_ok]
  exact walk _

omit regular in
theorem root_spec (n) : ⦃⌜True⌝⦄ name.Name.is_root n ⦃⇓? b => ⌜b = true ↔ n.segments.val = []⌝⦄ :=
  partial_iff.mpr fun _ _ e => by cases (nameIsRoot n).symm.trans e; simp

omit regular in
theorem direct_spec (n) : ⦃⌜True⌝⦄ policy.expand.Policy.direct_visibility p subject n
    ⦃⇓? b => ⌜b = true ↔ ∃ a ∈ p.bindings.val, a.recipient = .Subject subject ∧ a.grant.effect = .Permit ∧
      a.grant.private = false ∧ a.grant.scope = n⌝⦄ := by
  have walk := fun xs => seek_any (fun a : store.Assignment => a.recipient = .Subject subject ∧ a.grant.effect = .Permit ∧
      a.grant.private = false ∧ a.grant.scope = n)
    (body := fun it => policy.expand.Policy.direct_visibility_loop.body subject n it)
    (by
      intro it; unfold policy.expand.Policy.direct_visibility_loop.body policy.expand.names_own_scope policy.expand.same_name
      returned [effect_spec]; stepped) xs
  unfold policy.expand.Policy.direct_visibility policy.expand.Policy.direct_visibility_loop
  simp only [core.slice.iter.iter_eq_ok, bind_ok]
  exact walk _

omit regular in
theorem declared_spec (n) : ⦃⌜True⌝⦄ policy.expand.Policy.declared_visible p subject n
    ⦃⇓? b => ⌜b = true ↔ ∃ e ∈ p.visible_parents.val, e.subject = subject ∧ e.scope = n⌝⦄ := by
  have walk := fun xs => seek_any (fun e : store.VisibleParent => e.subject = subject ∧ e.scope = n)
    (body := fun it => policy.expand.Policy.declared_visible_loop.body subject n it)
    (by intro it; unfold policy.expand.Policy.declared_visible_loop.body policy.expand.same_name; returned; stepped) xs
  unfold policy.expand.Policy.declared_visible policy.expand.Policy.declared_visible_loop
  simp only [core.slice.iter.iter_eq_ok, bind_ok]
  exact walk _

omit regular in
theorem local_spec (n) : ⦃⌜True⌝⦄ policy.expand.Policy.local_parent c n
    ⦃⇓? b => ⌜b = false ↔ IsResource c n ∧ ∃ r ∈ c.resources.val, ∃ q ∈ r.patterns.val, Binds q n⌝⦄ := by
  have walk := fun xs => seek_any (fun r : descriptor.Resource => ∃ q ∈ r.patterns.val, Binds q n)
    (body := fun it => policy.expand.Policy.resource_matches_exact_loop.body n it)
    (by
      intro it; unfold policy.expand.Policy.resource_matches_exact_loop.body policy.expand.resource_patterns_match
      returned [bound_at_spec]; stepped) xs
  unfold policy.expand.Policy.local_parent policy.expand.Policy.resource_matches_exact policy.expand.Policy.resource_matches_exact_loop
  simp only [core.slice.iter.iter_eq_ok, alloc.vec.Vec.deref_eq, bind_ok]
  returned [root_spec, is_resource_spec, walk] <;> simp_all [IsResource]

omit regular in
theorem collection_spec (n) : ⦃⌜True⌝⦄ policy.expand.Policy.is_collection_prefix c n
    ⦃⇓? b => ⌜b = true ↔ n.segments.val.length % 2 = 1 ∧ ∃ r ∈ c.resources.val, ∃ q ∈ r.patterns.val, Reaches q n⌝⦄ := by
  have walk := fun xs => seek_any (fun r : descriptor.Resource => ∃ q ∈ r.patterns.val, Reaches q n)
    (body := fun it => policy.expand.Policy.is_collection_prefix_loop.body n it)
    (by intro it; unfold policy.expand.Policy.is_collection_prefix_loop.body; returned [reached_spec]; stepped) xs
  unfold policy.expand.Policy.is_collection_prefix policy.expand.Policy.is_collection_prefix_loop
  simp only [core.slice.iter.iter_eq_ok, alloc.vec.Vec.deref_eq, bind_ok]
  returned [root_spec, walk] <;> simp_all [usize_eq] <;> omega

attribute [local spec high] parent_spec

theorem reveals_spec (n) (visible : Slice name.Name) : ⦃⌜True⌝⦄ policy.expand.Policy.visible_step p c subject n visible
    ⦃⇓? b => ⌜b = true ↔ Reveals p c subject (· ∈ visible.val) n⌝⦄ := by
  have seen := observes_spec p c subject regular
  have matched : ∀ {known}, Observes p c subject known n → ∃ r ∈ c.resources.val, ∃ q ∈ r.patterns.val, Binds q n :=
    fun ⟨r, hr, q, _⟩ => ⟨r, hr, q⟩
  have rooted : n.segments.val = [] → ¬ IsResource c n := fun h r => r.1 h
  have above : ∀ m, Parent n m → ((∃ m, Parent n m ∧ m ∈ visible.val) ↔ m ∈ visible.val) := fun m h =>
    ⟨fun ⟨m', h', k⟩ => h'.unique h ▸ k, fun k => ⟨m, h, k⟩⟩
  unfold policy.expand.Policy.visible_step Reveals
  returned [direct_spec, declared_spec, root_spec, local_spec, collection_spec, is_resource_spec, seen, contains_spec, parent_spec]
  all_goals grind

theorem prefixes_spec (n) : ⦃⌜True⌝⦄ policy.expand.Policy.visible_prefixes p c subject n
    ⦃⇓? v => ⌜∀ m, m ∈ v.val ↔ Covers m n ∧ Nameable p c subject m⌝⦄ := by
  have walk := loop_partial (body := fun (x : alloc.vec.Vec name.Name × Std.Usize) =>
      policy.expand.Policy.visible_prefixes_loop.body p c subject n x.1 x.2)
    (fun x => 1 ≤ x.2.val ∧ ∀ m, m ∈ x.1.val ↔ Covers m n ∧ m.segments.val.length < x.2.val ∧ Nameable p c subject m)
    (fun v => ∀ m, m ∈ v.val ↔ Covers m n ∧ Nameable p c subject m)
    (by
      rintro ⟨v, depth⟩ ⟨pos, all⟩
      dsimp only at pos all ⊢
      unfold policy.expand.Policy.visible_prefixes_loop.body
      have cut : ∀ d, ⦃⌜True⌝⦄ name.Name.prefix n d ⦃⇓? m => ⌜m.segments.val = n.segments.val.take d.val⌝⦄ := fun d =>
        partial_iff.mpr fun _ _ e => by cases (namePrefix n d).symm.trans e; rfl
      have known : ∀ m : name.Name, m.segments.val = n.segments.val.take depth.val → depth.val ≤ n.segments.val.length →
          (Reveals p c subject (· ∈ v.val) m ↔ Nameable p c subject m) := fun m e le => by
        have above : Covers m n := by unfold Covers; rw [e]; exact List.take_prefix ..
        have len : m.segments.val.length = depth.val := by rw [e, List.length_take]; omega
        constructor
        · exact fun h => .step _ (fun x hx => ((all x).mp hx).2.2) h
        · intro h
          rcases nameable_iff.mp h with h | h
          · rw [h] at len; simp at len; omega
          · refine h.narrow fun x cov ne hx => (all x).mpr ⟨cov.trans above, ?_, hx⟩
            rcases Nat.lt_or_eq_of_le cov.length_le with lt | eq
            · omega
            · exact (ne (Answer.name_same (cov.eq_of_length eq))).elim
      have step := reveals_spec p c subject regular
      have latest : ∀ r : name.Name, r.segments.val = n.segments.val.take depth.val → depth.val ≤ n.segments.val.length →
          Covers r n ∧ r.segments.val.length = depth.val ∧ ∀ m, Covers m n → m.segments.val.length = depth.val → m = r :=
        fun r e le => ⟨by unfold Covers; rw [e]; exact List.take_prefix .., by rw [e, List.length_take]; omega,
          fun m cov len => Answer.name_same (by rw [e, ← len]; exact List.prefix_iff_eq_take.mp cov)⟩
      have upto : ¬ depth.val ≤ n.segments.val.length → ∀ m, Covers m n → m.segments.val.length < depth.val :=
        fun no m cov => by have := cov.length_le; omega
      returned [cut, step]
      · have le : depth.val ≤ n.segments.val.length := ‹depth ≤ _›
        have k := known _ ‹_› le
        obtain ⟨c1, c2, c3⟩ := latest _ ‹_› le
        refine ⟨by omega, fun m => ?_⟩
        have := all m
        simp only [‹_ = v.val ++ [_]›, List.mem_append, List.mem_singleton]
        grind
      · have le : depth.val ≤ n.segments.val.length := ‹depth ≤ _›
        have k := known _ ‹_› le
        obtain ⟨c1, c2, c3⟩ := latest _ ‹_› le
        refine ⟨by omega, fun m => ?_⟩
        have := all m
        grind
      · have no : ¬ depth.val ≤ n.segments.val.length := ‹¬ depth ≤ _›
        intro m
        have := all m; have := upto no m
        grind)
  unfold policy.expand.Policy.visible_prefixes policy.expand.Policy.visible_prefixes_loop
  returned [walk]
  intro e
  refine ⟨Nat.le_refl _, fun m => ?_⟩
  have root : m.segments.val = [] → m = { segments := alloc.vec.Vec.new name.Text } := fun h => Answer.name_same h
  have below : Covers ({ segments := alloc.vec.Vec.new name.Text } : name.Name) n := List.nil_prefix
  have seen : Nameable p c subject { segments := alloc.vec.Vec.new name.Text } := nameable_iff.mpr (.inl rfl)
  rw [e]
  simp only [alloc.vec.Vec.new, List.nil_append, List.mem_singleton, Nat.lt_one_iff, List.length_eq_zero_iff] at *
  exact ⟨fun h => h ▸ ⟨below, rfl, seen⟩, fun h => root h.2.1⟩

theorem nameable_spec (n) : ⦃⌜True⌝⦄ policy.expand.Policy.is_visible p c subject n
    ⦃⇓? b => ⌜b = true ↔ Nameable p c subject n⌝⦄ := by
  unfold policy.expand.Policy.is_visible
  have all := prefixes_spec p c subject regular
  returned [all, contains_spec, root_spec]
  · exact iff_of_true (by trivial) (.root (‹_ ↔ n.segments.val = []›.mp ‹_›))
  · have cov : Covers n n := List.prefix_rfl
    grind
end
end AuthzProof.Grants
