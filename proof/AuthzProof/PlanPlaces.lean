module
public import AuthzProof.PlanTexts
public import AuthzProof.Alternation

/-! Where a direct name stands among a binding's patterns is what PlanRules says (§4.1). -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
open scoped Classical

set_option linter.deprecated.syntax false

namespace AuthzProof.PlanPlaces
open Triple RequestTree PlanRules PlanPaths PlanTexts
open GuardsSplit (less_any)
open Scan (First)
open Hierarchy (Binds above)

theorem binds_any (p : domain.Pattern) (n : name.Name) : ⦃⌜True⌝⦄ domain.Pattern.matches p n ⦃⇓? b => ⌜b = true ↔ Binds p n⌝⦄ :=
  partial_iff.mpr fun _ r e => by
    obtain ⟨b, run, means⟩ := Hierarchy.pattern_matches p n
    rw [run] at e; cases e; exact means

theorem segment_any (s : Slice Std.U8) : ⦃⌜True⌝⦄ name.valid_segment s ⦃⇓? b => ⌜b = true ↔ Segment s.val⌝⦄ :=
  partial_iff.mpr fun _ r e => by
    obtain ⟨b, run, means⟩ := segmentTest s
    rw [run] at e; cases e; exact means

theorem name_parse_any (s : Slice Std.U8) : ⦃⌜True⌝⦄ name.Name.parse s ⦃⇓? r => ⌜∀ p, r = .Ok p ↔ Spells s.val p⌝⦄ :=
  partial_iff.mpr fun _ _ e p => by rw [← NameParse.success utf8Test s p, e]; simp

theorem atom_clone_any (a : domain.Atom) : ⦃⌜True⌝⦄ domain.Atom.Insts.CoreCloneClone.clone a ⦃⇓? r => ⌜r = a⌝⦄ :=
  partial_iff.mpr fun _ _ e => by rw [Alternation.atom_same] at e; cases e; rfl

theorem allowed_any (wild : Slice name.Text) (t : name.Text) : ⦃⌜True⌝⦄ request.allowed wild t ⦃⇓? r => ⌜r = true ↔ t ∈ wild.val⌝⦄ := by
  have walk := loop_partial (body := fun it => request.allowed_loop.body t it)
    (fun it => t ∈ it.remaining ↔ t ∈ wild.val) (fun r => r = true ↔ t ∈ wild.val)
    (by
      intro it inv
      rw [← inv]
      unfold request.allowed_loop.body
      places
      all_goals first
        | (have e := GuardsStand.finished ‹_› ‹_›; rw [e]; simp; done)
        | (have e := GuardsStand.advanced ‹_› ‹_›; rw [e]; simp only [decide_eq_true_eq, List.mem_cons] at *; grind))
    ⟨wild.val⟩ Iff.rfl
  exact walk

/-- Narrowing, position by position. -/
theorem narrows_iff {wild : List name.Text} {p q : domain.Pattern} {xs : List Bytes} : Narrows wild p xs q ↔
    p.atoms.val.length = xs.length ∧ q.atoms.val.length = p.atoms.val.length ∧
      ∀ (i : Nat) a s o, p.atoms.val[i]? = some a → xs[i]? = some s → q.atoms.val[i]? = some o → Narrow wild a s o := by
  simp only [Narrows, Each, List.length_zip]
  constructor
  · rintro ⟨⟨len, all⟩, same⟩
    exact ⟨same, by omega, fun i a s o ha hs ho => all i (a, s) o (by simp [List.getElem?_zip_eq_some, ha, hs]) ho⟩
  · rintro ⟨same, len, all⟩
    refine ⟨⟨by omega, fun i x o hx ho => ?_⟩, same⟩
    obtain ⟨ha, hs⟩ := List.getElem?_zip_eq_some.mp hx
    exact all i x.1 x.2 o ha hs ho

set_option maxHeartbeats 2000000 in
theorem restrict_any (p : domain.Pattern) (parts_ wild : Slice name.Text) : ⦃⌜True⌝⦄ request.restrict p parts_ wild
    ⦃⇓? r => ⌜match r with
      | some q => Narrows wild.val p (parts_.val.map Slice.val) q
      | none => ∀ q, ¬ Narrows wild.val p (parts_.val.map Slice.val) q⌝⦄ := by
  have one := allowed_any
  have two := atom_clone_any
  have three := segment_any
  have four := text_clone_any
  have walk (same : p.atoms.val.length = parts_.val.length) := loop_partial
    (body := fun (s : core.slice.iter.Iter name.Text × alloc.vec.Vec domain.Atom) => request.restrict_loop.body p.atoms wild s.1 s.2)
    (fun s => s.1.remaining = parts_.val.drop s.2.val.length ∧ s.2.val.length ≤ parts_.val.length ∧
      ∀ (i : Nat) a t o, p.atoms.val[i]? = some a → parts_.val[i]? = some t → s.2.val[i]? = some o → Narrow wild.val a t.val o)
    (fun r => match r with
      | some q => Narrows wild.val p (parts_.val.map Slice.val) q
      | none => ∀ q, ¬ Narrows wild.val p (parts_.val.map Slice.val) q)
    (by
      rintro ⟨it, atoms⟩ ⟨rest, few, inv⟩
      dsimp only at rest few inv ⊢
      -- The part standing next, and what a refusal of it means.
      have next : ∀ t more, it.remaining = t :: more → parts_.val[atoms.val.length]? = some t ∧ more = parts_.val.drop (atoms.val.length + 1) := by
        intro t more e
        rw [rest] at e
        have at_ : parts_.val[atoms.val.length]? = some t := by
          rw [← List.head?_drop, e]; rfl
        exact ⟨at_, by rw [← List.tail_drop, e]; rfl⟩
      have refuse : ∀ a t, p.atoms.val[atoms.val.length]? = some a → parts_.val[atoms.val.length]? = some t →
          (∀ o, ¬ Narrow wild.val a t.val o) → ∀ q, ¬ Narrows wild.val p (parts_.val.map Slice.val) q := by
        intro a t ha ht no q h
        obtain ⟨_, len, all⟩ := narrows_iff.mp h
        have lt := (List.getElem?_eq_some_iff.mp ha).1
        exact no _ (all _ a t.val _ ha (by simp [ht]) (List.getElem?_eq_getElem (by omega)))
      have grow : ∀ a t o (atoms' : alloc.vec.Vec domain.Atom), p.atoms.val[atoms.val.length]? = some a → parts_.val[atoms.val.length]? = some t →
          Narrow wild.val a t.val o → atoms'.val = atoms.val ++ [o] → ∀ (i : Nat) a t o, p.atoms.val[i]? = some a → parts_.val[i]? = some t →
            atoms'.val[i]? = some o → Narrow wild.val a t.val o := by
        intro a t o atoms' ha ht narrow e i a' t' o' ha' ht' ho'
        rw [e, List.getElem?_append] at ho'
        split at ho'
        · exact inv i a' t' o' ha' ht' ho'
        · obtain ⟨rfl, rfl⟩ : i = atoms.val.length ∧ o = o' := by
            have := List.getElem?_singleton (a := o) (i := i - atoms.val.length)
            rw [this] at ho'
            split at ho'
            · exact ⟨by omega, Option.some.inj ho'⟩
            · simp at ho'
          rw [ha] at ha'; rw [ht] at ht'
          cases ha'; cases ht'; exact narrow
      have dash : ∀ b c, (Array.make (⟨1, b⟩ : Std.Usize) [(⟨45, by decide⟩ : Std.U8)] c).to_slice.val = [Dash] := fun _ _ => rfl
      unfold request.restrict_loop.body
      places [one, two, three, four]
      · have e := GuardsStand.finished ‹_› ‹_›
        rw [rest, List.drop_eq_nil_iff] at e
        refine narrows_iff.mpr ⟨by simpa using same, show atoms.val.length = _ by omega, fun i a s o ha hs ho => ?_⟩
        rw [List.getElem?_map] at hs
        obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hs
        exact inv i a t o ha ht ho
      all_goals
        obtain ⟨at_, more⟩ := next _ _ (GuardsStand.advanced ‹_› ‹_›)
        rename p.atoms.val[_]? = some _ => atom
        change p.atoms.val[atoms.val.length]? = some _ at atom
        simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, Decidable.not_not, dash, same_text] at *
      all_goals first
        | (refine refuse _ _ atom at_ ?_
           rintro o (⟨isDash, _, v, known, e⟩ | ⟨notDash, seg, lit, _⟩) <;> simp_all
           done)
        | (rename (_ : alloc.vec.Vec domain.Atom).val = atoms.val ++ [_] => grown
           have lt := (List.getElem?_eq_some_iff.mp at_).1
           refine ⟨by rw [grown]; simpa using more, by rw [grown]; simp; omega, grow _ _ _ _ atom at_ ?_ grown⟩
           first
           | (rename _ = domain.Atom.Id _ => isId
              subst isId
              refine .inl ⟨by assumption, rfl, _, ?_, rfl⟩
              simp_all
              done)
           | exact .inr ⟨by assumption, by simp_all, by simp_all, _, rfl, rfl⟩))
    (⟨parts_.val⟩, alloc.vec.Vec.new _) ⟨by simp, by simp, by simp⟩
  unfold request.restrict request.restrict_loop
  places
  · rintro q ⟨_, len⟩
    rw [List.length_map] at len
    exact bne_iff_ne.mp ‹(_ != _) = true› (UScalar.val_inj len.symm)
  · refine walk ?_ trivial
    have len : Slice.len parts_ = p.atoms.len := Decidable.byContradiction fun h => ‹¬ (_ != _) = true› (bne_iff_ne.mpr h)
    exact (congrArg UScalar.val len).symm

theorem concrete_any (ps : Slice domain.Pattern) (n : name.Name) : ⦃⌜True⌝⦄ request.concrete ps n
    ⦃⇓? r => ⌜if ∃ p ∈ ps.val, Binds p n then r = .Concrete n else r = .Unbound⌝⦄ := by
  have one := binds_any
  have walk := loop_partial (body := fun it => request.concrete_loop.body n it)
    (fun it => (∃ p ∈ it.remaining, Binds p n) ↔ ∃ p ∈ ps.val, Binds p n)
    (fun r => if ∃ p ∈ ps.val, Binds p n then r = .Concrete n else r = .Unbound)
    (by
      intro it inv
      simp only [← inv]
      unfold request.concrete_loop.body
      places [one]
      all_goals first
        | (have e := GuardsStand.finished ‹_› ‹_›; rw [e]; simp; done)
        | (have e := GuardsStand.advanced ‹_› ‹_›; simp only [e, List.mem_cons]; grind))
    ⟨ps.val⟩ Iff.rfl
  exact walk

theorem root_parent_any (ps : Slice domain.Pattern) : ⦃⌜True⌝⦄ request.root_parent ps
    ⦃⇓? r => ⌜if ∃ p ∈ ps.val, p.atoms.val = [] then Root r else r = .Unbound⌝⦄ := by
  have walk := loop_partial (body := fun it => request.root_parent_loop.body it)
    (fun it => (∃ p ∈ it.remaining, p.atoms.val = []) ↔ ∃ p ∈ ps.val, p.atoms.val = [])
    (fun r => if ∃ p ∈ ps.val, p.atoms.val = [] then Root r else r = .Unbound)
    (by
      intro it inv
      simp only [← inv]
      unfold request.root_parent_loop.body
      places
      all_goals first
        | (have e := GuardsStand.finished ‹_› ‹_›; rw [e]; simp; done)
        | (have e := GuardsStand.advanced ‹_› ‹_›; simp only [e, List.mem_cons]; simp_all [Root]; done))
    ⟨ps.val⟩ Iff.rfl
  exact walk

end AuthzProof.PlanPlaces
